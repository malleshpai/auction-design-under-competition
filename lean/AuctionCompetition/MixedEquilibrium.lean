import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.FixedPointExistence
import AuctionCompetition.PureAskingFail
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Mixed-Strategy Equilibrium Existence and Large-Market Convergence (Section 5.3 & Appendix D)

Formalizes the three main-paper mixed-equilibrium results of Mallesh M. Pai,
*Auction Design under Competition* (`paper/auction-design-under-competition.tex`):

1. **Theorem 6 (`thm_mixed_exist`, `thm_mixed_asking_price_eq_exists`)**:
   Symmetric mixed asking-price equilibrium existence in duopoly (`m = 2`),
   proved via finite-grid approximation + `nash_symmetric_mixed_eq` + Prokhorov
   weak-* compactness + uniform convergence from `apRev_continuous`.

2. **Proposition 6 (`prop_sz_exist`, `prop_sz_singleton`)**:
   General symmetric mixed-strategy equilibrium existence on `(Δ_K)^m` for arbitrary
   `m ≥ 2`, `n ≥ 2`, `K ≥ 1` with a Borel measurable, permutation-equivariant sharing rule
   (Simon–Zame 1990), proved via dense grids, Prokhorov compactness, conditional-kernel
   disintegration (`Measure.condKernel`), and a strictly convex penalty-limit selector.

3. **Theorem 7(ii) (`thm_mixed_largen_convergence`, `thm_mixed_largen_bottom_support`,
   `thm_mixed_largen`)**:
   Large-`n` convergence of duopoly mixed asking-price equilibria to the first-best payoff
   limit (`mixedRev → 1`, `mixedBS → 0`, `mixedW → 2`), and exponential persistent support
   above any `ε₀ < v₂^{inf}` when `a = 0`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal NNReal

namespace AuctionCompetition

/-!
## Part 1: Theorem 6 — Symmetric Mixed Asking-Price Equilibrium Existence in Duopoly
-/

section DuopolyMixedEquilibrium

instance : MeasurableSpace APParam := borel APParam
instance : BorelSpace APParam := ⟨rfl⟩
instance : Nonempty APParam := ⟨APParam.spa 0 le_rfl zero_le_one⟩

/-- Discrete Borel probability measure `∑ i, x i • δ_{G i}` induced by simplex weights
`x ∈ stdSimplex d` on a finite grid `G : Fin (d + 1) → X`. -/
noncomputable def finDiscreteProb {X : Type*} [MeasurableSpace X]
    {d : ℕ} (G : Fin (d + 1) → X) {x : Fin (d + 1) → ℝ} (hx : x ∈ stdSimplex d) :
    ProbabilityMeasure X :=
  ⟨∑ i : Fin (d + 1), ENNReal.ofReal (x i) • Measure.dirac (G i), by
    constructor
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hx.1 i), hx.2, ENNReal.ofReal_one]⟩

/-- Integration against `finDiscreteProb` equals the weighted finite sum. -/
lemma integral_finDiscreteProb {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {d : ℕ} (G : Fin (d + 1) → X) {x : Fin (d + 1) → ℝ} (hx : x ∈ stdSimplex d)
    (f : X → ℝ) :
    ∫ p, f p ∂(finDiscreteProb G hx : Measure X) = ∑ i : Fin (d + 1), x i * f (G i) := by
  change ∫ p, f p ∂(∑ i : Fin (d + 1), ENNReal.ofReal (x i) • Measure.dirac (G i)) = _
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
      Integrable f (ENNReal.ofReal (x i) • Measure.dirac (G i)) := fun i _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hx.1 i), smul_eq_mul]

/-- Simplex dimension for the `k`-th asking-price grid (`apGridDim k + 1 = (k + 2)²`). -/
private def apGridDim (k : ℕ) : ℕ := k * k + 4 * k + 3

private lemma apGridDim_succ (k : ℕ) : apGridDim k + 1 = (k + 2) * (k + 2) := by
  unfold apGridDim; ring

/-- Dense finite grid on `APParam` of mesh `≤ 1 / (k + 1)`. -/
private noncomputable def apGrid (k : ℕ) : Fin (apGridDim k + 1) → APParam := fun idx =>
  let N : ℕ := k + 1
  let e : Fin (apGridDim k + 1) ≃ Fin (N + 1) × Fin (N + 1) :=
    (finCongr (apGridDim_succ k)).trans finProdFinEquiv.symm
  let ij := e idx
  let a := min ij.1.val ij.2.val
  let b := max ij.1.val ij.2.val
  have hb_le : b ≤ N := max_le (Nat.lt_succ_iff.mp ij.1.isLt) (Nat.lt_succ_iff.mp ij.2.isLt)
  APParam.mk ((a : ℝ) / (N : ℝ)) ((b : ℝ) / (N : ℝ))
    (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_max) (by positivity))
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hb_le))

private lemma apGrid_dense (k : ℕ) (p : APParam) :
    ∃ idx, dist (apGrid k idx) p ≤ 1 / ((k : ℝ) + 1) := by
  set N : ℕ := k + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let a : ℕ := min N ⌊p.r * (N : ℝ)⌋₊
  let b : ℕ := min N ⌊p.β * (N : ℝ)⌋₊
  have hab : a ≤ b := min_le_min_left N (Nat.floor_mono (mul_le_mul_of_nonneg_right p.hrβ hNpos.le))
  have haN : a < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
  have hbN : b < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
  let e : Fin (apGridDim k + 1) ≃ Fin (N + 1) × Fin (N + 1) :=
    (finCongr (apGridDim_succ k)).trans finProdFinEquiv.symm
  let idx := e.symm (⟨a, haN⟩, ⟨b, hbN⟩)
  refine ⟨idx, ?_⟩
  have hval : apGrid k idx = APParam.mk ((a : ℝ) / (N : ℝ)) ((b : ℝ) / (N : ℝ))
      (div_nonneg (Nat.cast_nonneg _) hNpos.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast hab) hNpos.le)
      ((div_le_one hNpos).mpr (by exact_mod_cast min_le_left N _)) := by
    apply APParam.ext <;> simp [apGrid, idx, e, N, min_eq_left hab, max_eq_right hab]
  rw [hval]
  have hcoord : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → |((min N ⌊t * (N : ℝ)⌋₊ : ℕ) : ℝ) / (N : ℝ) - t| ≤ 1 / (N : ℝ) := by
    intro t ht0 ht1
    have hmul_nn : 0 ≤ t * (N : ℝ) := mul_nonneg ht0 hNpos.le
    have hmul_le : t * (N : ℝ) ≤ (N : ℝ) := by nlinarith
    have hfl_le : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le hmul_nn
    have hfl_le_N : ⌊t * (N : ℝ)⌋₊ ≤ N := by exact_mod_cast hfl_le.trans hmul_le
    rw [min_eq_right hfl_le_N]
    have hlt_succ : t * (N : ℝ) < (⌊t * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have h1 : (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) - t + 1 / (N : ℝ) =
          ((⌊t * (N : ℝ)⌋₊ : ℝ) + 1 - t * (N : ℝ)) / (N : ℝ) := by field_simp [hNpos.ne']; ring
      have h2 : 0 ≤ ((⌊t * (N : ℝ)⌋₊ : ℝ) + 1 - t * (N : ℝ)) / (N : ℝ) :=
        div_nonneg (by linarith) hNpos.le
      linarith
    · have : (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) - t ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hNpos]; exact hfl_le
      linarith [div_pos zero_lt_one hNpos]
  change max (dist ((a : ℝ) / (N : ℝ)) p.r) (dist ((b : ℝ) / (N : ℝ)) p.β) ≤ 1 / ((k : ℝ) + 1)
  have hcast : ((k : ℝ) + 1) = (N : ℝ) := by simp [N]
  rw [hcast, Real.dist_eq, Real.dist_eq]
  exact max_le (hcoord p.hr0 p.hr1) (hcoord p.hβ0 p.hβ1)

/-- Uniform convergence of `p₁ ↦ ∫ p₂, f (p₁, p₂) ∂σ_r` along any weakly convergent sequence
`σ_r → σ*` of probability measures when `f : X × Y → ℝ` is continuous on compact metric spaces. -/
lemma tendsto_integral_param_uniform {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → ℝ} (hf : Continuous f)
    {σs : ℕ → ProbabilityMeasure Y} {σstar : ProbabilityMeasure Y}
    (hσ : Tendsto σs atTop (𝓝 σstar)) :
    ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ x : X,
      |(∫ y, f (x, y) ∂(σs r : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y))| < ε := by
  intro ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ_unif⟩ := huc (ε / 3) (by linarith)
  -- Cover compact `X` by finitely many `δ`-balls
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x δ) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  -- For each center `c ∈ C`, weak convergence gives convergence of `∫ y, f (c, y) ∂σ_r`
  have hcenter : ∀ c ∈ C, ∃ R : ℕ, ∀ r ≥ R,
      |(∫ y, f (c, y) ∂(σs r : Measure Y)) - (∫ y, f (c, y) ∂(σstar : Measure Y))| < ε / 3 := by
    intro c _
    let gc : BoundedContinuousFunction Y ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun y => f (c, y), hf.comp (continuous_const.prodMk continuous_id)⟩
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hσ) gc
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨R, hR⟩ := hlim (ε / 3) (by linarith)
    exact ⟨R, fun r hr => by simpa [Real.dist_eq, gc] using hR r hr⟩
  choose R_c hR_c using hcenter
  let R : ℕ := C.attach.sup (fun c => R_c c.1 c.2)
  refine ⟨R, fun r hr x => ?_⟩
  have hx_cov : x ∈ ⋃ c ∈ C, Metric.ball c δ := hC (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop] at hx_cov
  obtain ⟨c, hcC, hxc⟩ := hx_cov
  have hxc' : dist x c < δ := Metric.mem_ball.mp hxc
  have hdiff_pt : ∀ y : Y, |f (x, y) - f (c, y)| ≤ ε / 3 := fun y => by
    have hd : dist (x, y) (c, y) < δ := by
      change max (dist x c) (dist y y) < δ
      rw [dist_self]; exact max_lt hxc' hδ
    exact (le_of_lt (by simpa [Real.dist_eq] using hδ_unif hd))
  have hint_fn : ∀ (μ : ProbabilityMeasure Y) (z : X), Integrable (fun y => f (z, y)) (μ : Measure Y) :=
    fun μ z => (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_int : ∀ μ : ProbabilityMeasure Y,
      |(∫ y, f (x, y) ∂(μ : Measure Y)) - (∫ y, f (c, y) ∂(μ : Measure Y))| ≤ ε / 3 := by
    intro μ
    rw [← integral_sub (hint_fn μ x) (hint_fn μ c)]
    calc |∫ y, (f (x, y) - f (c, y)) ∂(μ : Measure Y)|
        ≤ ∫ y, |f (x, y) - f (c, y)| ∂(μ : Measure Y) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y => f (x, y) - f (c, y))
      _ ≤ ∫ _y, (ε / 3) ∂(μ : Measure Y) :=
          integral_mono ((hint_fn μ x).sub (hint_fn μ c)).abs (integrable_const _) hdiff_pt
      _ = ε / 3 := by simp
  have hR_le : R_c c hcC ≤ R := Finset.le_sup (f := fun c : {a // a ∈ C} => R_c c.1 c.2)
    (Finset.mem_attach C ⟨c, hcC⟩)
  have hmid := hR_c c hcC r (le_trans hR_le hr)
  have h1 := hdiff_int (σs r)
  have h2 := hdiff_int σstar
  have hA := abs_add_le ((∫ y, f (x, y) ∂(σs r : Measure Y)) - (∫ y, f (c, y) ∂(σs r : Measure Y)))
    ((∫ y, f (c, y) ∂(σs r : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y)))
  have hB := abs_add_le ((∫ y, f (c, y) ∂(σs r : Measure Y)) - (∫ y, f (c, y) ∂(σstar : Measure Y)))
    ((∫ y, f (c, y) ∂(σstar : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y)))
  have htri : |(∫ y, f (x, y) ∂(σs r : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y))| ≤
      |(∫ y, f (x, y) ∂(σs r : Measure Y)) - (∫ y, f (c, y) ∂(σs r : Measure Y))| +
      |(∫ y, f (c, y) ∂(σs r : Measure Y)) - (∫ y, f (c, y) ∂(σstar : Measure Y))| +
      |(∫ y, f (c, y) ∂(σstar : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y))| := by
    have heq1 : (∫ y, f (x, y) ∂(σs r : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y)) =
        ((∫ y, f (x, y) ∂(σs r : Measure Y)) - (∫ y, f (c, y) ∂(σs r : Measure Y))) +
        ((∫ y, f (c, y) ∂(σs r : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y))) := by ring
    have heq2 : (∫ y, f (c, y) ∂(σs r : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y)) =
        ((∫ y, f (c, y) ∂(σs r : Measure Y)) - (∫ y, f (c, y) ∂(σstar : Measure Y))) +
        ((∫ y, f (c, y) ∂(σstar : Measure Y)) - (∫ y, f (x, y) ∂(σstar : Measure Y))) := by ring
    rw [heq1, heq2]; rw [heq2] at hA; linarith
  rw [abs_sub_comm (∫ y, f (c, y) ∂(σstar : Measure Y))] at htri
  linarith

/-- Continuity of `x ↦ ∫ y, f (x, y) ∂σ` when `f : X × Y → ℝ` is continuous on compact metric spaces. -/
lemma continuous_integral_param {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → ℝ} (hf : Continuous f) (σ : ProbabilityMeasure Y) :
    Continuous (fun x : X => ∫ y, f (x, y) ∂(σ : Measure Y)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ_unif⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  have hint : ∀ z : X, Integrable (fun y => f (z, y)) (σ : Measure Y) := fun z =>
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hint x') (hint x)]
  calc |∫ y, (f (x', y) - f (x, y)) ∂(σ : Measure Y)|
      ≤ ∫ y, |f (x', y) - f (x, y)| ∂(σ : Measure Y) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun y => f (x', y) - f (x, y))
    _ ≤ ∫ _y, (ε / 2) ∂(σ : Measure Y) := by
        apply integral_mono ((hint x').sub (hint x)).abs (integrable_const _)
        intro y
        have hd : dist (x', y) (x, y) < δ := by
          change max (dist x' x) (dist y y) < δ
          rw [dist_self]; exact max_lt hx' hδ
        exact (le_of_lt (by simpa [Real.dist_eq] using hδ_unif hd))
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

/-- **Main-Paper Theorem 6(ii) (`thm_mixed_asking_price_eq_exists`)**:
For any duopoly market `M` (`M.m = 2`), the symmetric asking-price game `(APParam, apRev M hm)`
admits a symmetric mixed-strategy Nash equilibrium `σ* : ProbabilityMeasure APParam`:
every pure asking price `p₁ : APParam` (and hence every mixed strategy `σ' : ProbabilityMeasure APParam`)
earns at most the equilibrium payoff against `σ*`. -/
theorem thm_mixed_asking_price_eq_exists (M : Market) (hm : M.m = 2) :
    ∃ σ : ProbabilityMeasure APParam,
      (∀ p₁ : APParam,
        ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam) ≤
          ∫ p₁', ∫ p₂, apRev M hm p₁' p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)) ∧
      (∀ σ' : ProbabilityMeasure APParam,
        ∫ p₁, ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam) ∂(σ' : Measure APParam) ≤
          ∫ p₁', ∫ p₂, apRev M hm p₁' p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)) := by
  -- Step 1: On each finite grid `apGrid k`, find a symmetric Nash equilibrium via `nash_symmetric_mixed_eq`
  have hgrid_eq : ∀ k : ℕ, ∃ x ∈ stdSimplex (apGridDim k),
      ∀ i, ∑ j, x j * apRev M hm (apGrid k i) (apGrid k j) ≤
        ∑ i', x i' * ∑ j, x j * apRev M hm (apGrid k i') (apGrid k j) := by
    intro k
    let d := apGridDim k
    let u : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x i =>
      ∑ j : Fin (d + 1), x j * apRev M hm (apGrid k i) (apGrid k j)
    have hu_cont : ContinuousOn u (stdSimplex d) := by
      have hc : Continuous u := by
        dsimp only [u]; fun_prop
      exact hc.continuousOn
    exact nash_symmetric_mixed_eq d u hu_cont
  choose xSeq hxSeq_mem hxSeq_nash using hgrid_eq
  let σSeq : ℕ → ProbabilityMeasure APParam := fun k => finDiscreteProb (apGrid k) (hxSeq_mem k)
  -- Step 2: Prokhorov compactness of `ProbabilityMeasure APParam` yields a convergent subsequence
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure APParam)) := isCompact_univ.isSeqCompact
  obtain ⟨σstar, _, φ, hφ_mono, hφ_lim⟩ := hseq (fun k => Set.mem_univ (σSeq k))
  have hf_cont : Continuous (fun q : APParam × APParam => apRev M hm q.1 q.2) := apRev_continuous M hm
  let Istar : APParam → ℝ := fun p₁ => ∫ p₂, apRev M hm p₁ p₂ ∂(σstar : Measure APParam)
  let Iseq : ℕ → APParam → ℝ := fun r p₁ => ∫ p₂, apRev M hm p₁ p₂ ∂(σSeq (φ r) : Measure APParam)
  have hIstar_cont : Continuous Istar := continuous_integral_param hf_cont σstar
  have hI_unif := tendsto_integral_param_uniform hf_cont hφ_lim
  -- Step 3: Double integral convergence `∫ Iseq r ∂σSeq (φ r) → ∫ Istar ∂σstar`
  have hdouble_lim : Tendsto (fun r => ∫ p₁, Iseq r p₁ ∂(σSeq (φ r) : Measure APParam)) atTop
      (𝓝 (∫ p₁, Istar p₁ ∂(σstar : Measure APParam))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := hI_unif (ε / 2) (half_pos hε)
    let gstar : BoundedContinuousFunction APParam ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨Istar, hIstar_cont⟩
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) gstar
    rw [Metric.tendsto_atTop] at hweak
    obtain ⟨R₂, hR₂⟩ := hweak (ε / 2) (half_pos hε)
    refine ⟨max R₁ R₂, fun r hr => ?_⟩
    rw [Real.dist_eq]
    have h1 : |(∫ p₁, Iseq r p₁ ∂(σSeq (φ r) : Measure APParam)) -
        (∫ p₁, Istar p₁ ∂(σSeq (φ r) : Measure APParam))| ≤ ε / 2 := by
      have hi1 : Integrable (Iseq r) (σSeq (φ r) : Measure APParam) :=
        (continuous_integral_param hf_cont (σSeq (φ r))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable Istar (σSeq (φ r) : Measure APParam) :=
        hIstar_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hi1 hi2]
      calc |∫ p₁, (Iseq r p₁ - Istar p₁) ∂(σSeq (φ r) : Measure APParam)|
          ≤ ∫ p₁, |Iseq r p₁ - Istar p₁| ∂(σSeq (φ r) : Measure APParam) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun p₁ => Iseq r p₁ - Istar p₁)
        _ ≤ ∫ _p₁, (ε / 2) ∂(σSeq (φ r) : Measure APParam) :=
            integral_mono (hi1.sub hi2).abs (integrable_const _)
              (fun p₁ => (by
                have h := hR₁ r (le_trans (le_max_left _ _) hr) p₁
                simpa only [Iseq, Istar, Function.comp_apply] using h.le))
        _ = ε / 2 := by simp
    have h2 : |(∫ p₁, Istar p₁ ∂(σSeq (φ r) : Measure APParam)) -
        (∫ p₁, Istar p₁ ∂(σstar : Measure APParam))| < ε / 2 := by
      simpa [Real.dist_eq, gstar] using hR₂ r (le_trans (le_max_right _ _) hr)
    have htri := abs_add_le
      ((∫ p₁, Iseq r p₁ ∂(σSeq (φ r) : Measure APParam)) - (∫ p₁, Istar p₁ ∂(σSeq (φ r) : Measure APParam)))
      ((∫ p₁, Istar p₁ ∂(σSeq (φ r) : Measure APParam)) - (∫ p₁, Istar p₁ ∂(σstar : Measure APParam)))
    have heq : (∫ p₁, Iseq r p₁ ∂(σSeq (φ r) : Measure APParam)) - (∫ p₁, Istar p₁ ∂(σstar : Measure APParam)) =
        ((∫ p₁, Iseq r p₁ ∂(σSeq (φ r) : Measure APParam)) - (∫ p₁, Istar p₁ ∂(σSeq (φ r) : Measure APParam))) +
        ((∫ p₁, Istar p₁ ∂(σSeq (φ r) : Measure APParam)) - (∫ p₁, Istar p₁ ∂(σstar : Measure APParam))) := by
      ring
    rw [heq]; linarith
  -- Step 4: Pass to the limit for every pure deviation `p₁ : APParam`
  have hpure : ∀ p₁ : APParam, Istar p₁ ≤ ∫ p₁', Istar p₁' ∂(σstar : Measure APParam) := by
    intro p₁
    choose idx hidx using fun r => apGrid_dense (φ r) p₁
    have hpt_lim : Tendsto (fun r => apGrid (φ r) (idx r)) atTop (𝓝 p₁) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hdiv : Tendsto (fun r : ℕ => (1 : ℝ) / ((φ r : ℝ) + 1)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun r : ℕ => ((φ r : ℝ) + 1)) atTop atTop := by
          have : Tendsto (fun r : ℕ => ((φ r + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
          simpa [Nat.cast_add] using this
        exact tendsto_const_nhds.div_atTop hnat
      obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hdiv) ε hε
      refine ⟨R, fun r hr => ?_⟩
      have h1 := hidx r
      have h2 := hR r hr
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      exact lt_of_le_of_lt h1 h2
    have hLHS_lim : Tendsto (fun r => Iseq r (apGrid (φ r) (idx r))) atTop (𝓝 (Istar p₁)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R₁, hR₁⟩ := hI_unif (ε / 2) (half_pos hε)
      have hcont_lim : Tendsto (fun r => Istar (apGrid (φ r) (idx r))) atTop (𝓝 (Istar p₁)) :=
        (hIstar_cont.tendsto p₁).comp hpt_lim
      obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hcont_lim) (ε / 2) (half_pos hε)
      refine ⟨max R₁ R₂, fun r hr => ?_⟩
      rw [Real.dist_eq]
      have h1 : |Iseq r (apGrid (φ r) (idx r)) - Istar (apGrid (φ r) (idx r))| < ε / 2 := by
        simpa only [Iseq, Istar, Function.comp_apply] using
          hR₁ r (le_trans (le_max_left _ _) hr) (apGrid (φ r) (idx r))
      have h2 : |Istar (apGrid (φ r) (idx r)) - Istar p₁| < ε / 2 := by
        simpa [Real.dist_eq] using hR₂ r (le_trans (le_max_right _ _) hr)
      have htri := abs_add_le (Iseq r (apGrid (φ r) (idx r)) - Istar (apGrid (φ r) (idx r)))
        (Istar (apGrid (φ r) (idx r)) - Istar p₁)
      have heq : Iseq r (apGrid (φ r) (idx r)) - Istar p₁ =
          (Iseq r (apGrid (φ r) (idx r)) - Istar (apGrid (φ r) (idx r))) +
          (Istar (apGrid (φ r) (idx r)) - Istar p₁) := by ring
      rw [heq]; linarith
    have hineq : ∀ r, Iseq r (apGrid (φ r) (idx r)) ≤
        ∫ p₁', Iseq r p₁' ∂(σSeq (φ r) : Measure APParam) := by
      intro r
      have hL : Iseq r (apGrid (φ r) (idx r)) =
          ∑ j, xSeq (φ r) j * apRev M hm (apGrid (φ r) (idx r)) (apGrid (φ r) j) :=
        integral_finDiscreteProb (apGrid (φ r)) (hxSeq_mem (φ r)) _
      have hR : ∫ p₁', Iseq r p₁' ∂(σSeq (φ r) : Measure APParam) =
          ∑ i', xSeq (φ r) i' * ∑ j, xSeq (φ r) j * apRev M hm (apGrid (φ r) i') (apGrid (φ r) j) := by
        rw [integral_finDiscreteProb (apGrid (φ r)) (hxSeq_mem (φ r)) (Iseq r)]
        refine Finset.sum_congr rfl fun i' _ => ?_
        dsimp only [Iseq]
        rw [integral_finDiscreteProb (apGrid (φ r)) (hxSeq_mem (φ r)) _]
      rw [hL, hR]
      exact hxSeq_nash (φ r) (idx r)
    exact le_of_tendsto_of_tendsto' hLHS_lim hdouble_lim hineq
  -- Step 5: Integrate over any mixed deviation `σ'`
  refine ⟨σstar, hpure, fun σ' => ?_⟩
  calc ∫ p₁, Istar p₁ ∂(σ' : Measure APParam)
      ≤ ∫ _p₁, (∫ p₁', Istar p₁' ∂(σstar : Measure APParam)) ∂(σ' : Measure APParam) :=
        integral_mono (hIstar_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) hpure
    _ = ∫ p₁', Istar p₁' ∂(σstar : Measure APParam) := by simp

/-- **Main-Paper Theorem 6 (`thm_mixed_exist`)**:
Bundled statement for duopoly (`M.m = 2`):
(i) Every pair `(p₁, p₂) : APParam × APParam` induces unique SR continuation revenues
    (`apRev M hm p₁ p₂`), jointly continuous on `APParam × APParam`.
(ii) The symmetric duopoly asking-price game `(APParam, apRev M hm)` admits a symmetric
    mixed-strategy Nash equilibrium `σ* : ProbabilityMeasure APParam`. -/
theorem thm_mixed_exist (M : Market) (hm : M.m = 2) :
    ((∀ (p₁ p₂ : APParam) (θ : VisitStrategy M),
        IsSR M (duopolyAPProfile M hm p₁ p₂) θ →
          sellerRev M (apMech p₁) θ 0 = apRev M hm p₁ p₂) ∧
      Continuous (fun q : APParam × APParam => apRev M hm q.1 q.2)) ∧
    (∃ σ : ProbabilityMeasure APParam,
      (∀ p₁ : APParam,
        ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam) ≤
          ∫ p₁', ∫ p₂, apRev M hm p₁' p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)) ∧
      (∀ σ' : ProbabilityMeasure APParam,
        ∫ p₁, ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam) ∂(σ' : Measure APParam) ≤
          ∫ p₁', ∫ p₂, apRev M hm p₁' p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam))) :=
  ⟨⟨fun p₁ p₂ _ hSR => apRev_eq_sellerRev M hm p₁ p₂ hSR, apRev_continuous M hm⟩,
   thm_mixed_asking_price_eq_exists M hm⟩

end DuopolyMixedEquilibrium

/-!
## Part 2: Proposition 6 — General Symmetric Mixed Equilibrium Existence on `(Δ_K)^m`
-/

section GeneralKPoolMixedEquilibrium

/-! ### Section 2.1: General Revenue Bounds and Integration-by-Parts Identities -/

/-- First-moment integration by parts for `effDist M θ j` on `[b, 1]` (`b ≤ 1`):
`∫ v in b..1, v * (θ.θ j v * M.f v) = 1 - b * G b - ∫ v in b..1, G v`. -/
lemma effDist_ibp_one (M : Market) (θ : VisitStrategy M) (j : Fin M.m)
    {b : ℝ} (hb1 : b ≤ 1) :
    let G := effDist M θ j
    ∫ v in b..1, v * (θ.θ j v * M.f v) = 1 - b * G b - ∫ v in b..1, G v := by
  intro G
  let w : ℝ → ℝ := fun t => θ.θ j t * M.f t
  have hG_cont : ContinuousOn G (Icc b 1) := (effDist_continuousOn θ j).mono Icc_subset_Iic_self
  have hw_ivl : IntervalIntegrable w volume b 1 := θ.mul_f_intervalIntegrable j hb1 le_rfl
  have hprod_int : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * w p.2)
      ((volume.restrict (Ioc b 1)).prod (volume.restrict (Ioc b 1))) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod hw_ivl.1
  have hF_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd |>.measurableSet
  have hF_int : Integrable (Function.uncurry fun u v => if u ≤ v then w v else 0)
      ((volume.restrict (Ioc b 1)).prod (volume.restrict (Ioc b 1))) := by
    have heq : (Function.uncurry fun u v => if u ≤ v then w v else 0) =
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p => (1 : ℝ) * w p.2) := by
      ext p; simp [Function.uncurry, Set.indicator]
    rw [heq]; exact hprod_int.indicator hF_meas
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hL : ∫ u in Ioc b 1, (∫ v in Ioc b 1, if u ≤ v then w v else 0) =
      (1 - b) - ∫ u in b..1, G u := by
    have hinner : ∀ u ∈ Ioc b 1, (∫ v in Ioc b 1, if u ≤ v then w v else 0) = 1 - G u := by
      intro u hu
      have hset : (∫ v in Ioc b 1, if u ≤ v then w v else 0) = ∫ v in Ioc b 1 ∩ Ici u, w v := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Ici]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun v _ => by simp [Set.indicator])
      rw [hset]
      have hinter : Ioc b 1 ∩ Ici u = Icc u 1 := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hu.1 h1, h2⟩, h1⟩⟩
      rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2]
      have hsub := effDist_sub θ j hu.2 le_rfl
      rw [vs_effDist_one] at hsub; linarith
    have hG_ivl : IntervalIntegrable G volume b 1 := hG_cont.intervalIntegrable_of_Icc hb1
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
        ← intervalIntegral.integral_of_le hb1,
        intervalIntegral.integral_sub intervalIntegrable_const hG_ivl,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hR : ∫ v in Ioc b 1, (∫ u in Ioc b 1, if u ≤ v then w v else 0) =
      (∫ v in b..1, v * w v) - b * (1 - G b) := by
    have hinner : ∀ v ∈ Ioc b 1, (∫ u in Ioc b 1, if u ≤ v then w v else 0) = (v - b) * w v := by
      intro v hv
      have hpull : (fun u => if u ≤ v then w v else 0) = (fun u => (if u ≤ v then (1 : ℝ) else 0) * w v) := by
        ext u; split_ifs <;> ring
      rw [hpull, MeasureTheory.integral_mul_const]
      congr 1
      have hset : (∫ u in Ioc b 1, if u ≤ v then (1 : ℝ) else 0) = ∫ _ in Ioc b 1 ∩ Iic v, (1 : ℝ) := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Iic]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u _ => by simp [Set.indicator])
      rw [hset]
      have hinter : Ioc b 1 ∩ Iic v = Ioc b v := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hv.2⟩, h2⟩⟩
      rw [hinter, ← intervalIntegral.integral_of_le hv.1.le, intervalIntegral.integral_const,
          smul_eq_mul, mul_one]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
        ← intervalIntegral.integral_of_le hb1]
    have hrw : (fun v => (v - b) * w v) = (fun v => v * w v - b * w v) := by ext v; ring
    have hvw : IntervalIntegrable (fun v => v * w v) volume b 1 :=
      (hw_ivl.continuousOn_mul continuousOn_id).congr_ae (Filter.Eventually.of_forall fun v => by simp only [id_eq])
    rw [hrw, intervalIntegral.integral_sub hvw (hw_ivl.const_mul b), intervalIntegral.integral_const_mul]
    have hgb : ∫ v in b..1, w v = 1 - G b := by
      have hsub := effDist_sub θ j hb1 le_rfl; rw [vs_effDist_one] at hsub; linarith
    rw [hgb]
  linarith [hswap, hL, hR]

/-- For any `HierarchicalMech`, `0 ≤ payment ≤ v * alloc ≤ alloc` on `[0, 1]`. -/
lemma payment_bounds_on_unit (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ payment M mech (effDist M θ j) v ∧
    payment M mech (effDist M θ j) v ≤ v * alloc M mech (effDist M θ j) v ∧
    v * alloc M mech (effDist M θ j) v ≤ alloc M mech (effDist M θ j) v := by
  let G := effDist M θ j
  have hmono := vs_effDist_monotoneOn θ j
  have hnn : ∀ u ≤ 1, 0 ≤ G u := fun u hu => effDist_nonneg θ j hu
  have ham := vs_alloc_monotoneOn M mech G hmono hnn
  have hxnn : 0 ≤ alloc M mech G v := alloc_nonneg M mech G hnn hv.2
  have hs_nn : 0 ≤ surplus M mech G v :=
    intervalIntegral.integral_nonneg hv.1 fun u hu => alloc_nonneg M mech G hnn (hu.2.trans hv.2)
  have hs_le : surplus M mech G v ≤ v * alloc M mech G v := by
    calc ∫ u in (0 : ℝ)..v, alloc M mech G u
        ≤ ∫ _u in (0 : ℝ)..v, alloc M mech G v :=
          intervalIntegral.integral_mono_on hv.1
            (alloc_intervalIntegrable M mech G hmono hnn zero_le_one hv.2)
            intervalIntegrable_const
            (fun u hu => ham (hu.2.trans hv.2) hv.2 hu.2)
      _ = v * alloc M mech G v := by simp [smul_eq_mul]
  unfold payment
  exact ⟨by linarith, by linarith, mul_le_of_le_one_left hxnn hv.2⟩

/-- Exact total allocation mass identity for ANY `HierarchicalMech` on `[0, b]` (`mech.r ≤ b ≤ 1`)
when `b` is not strictly inside any pool:
`n * ∫_0^b alloc(v) * θ_j(v) * f(v) dv = G(b)^n - G(mech.r)^n`.
In particular at `b = 1`, `n * ∫_a^1 alloc(v) * θ_j(v) * f(v) dv = 1 - G(mech.r)^n ≤ 1`. -/
lemma integral_alloc_mul_visit_eq (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) :
    (M.n : ℝ) * ∫ v in M.a..1, alloc M mech (effDist M θ j) v * (θ.θ j v * M.f v) =
      1 - (effDist M θ j mech.r) ^ M.n := by
  let G := effDist M θ j
  let w : ℝ → ℝ := fun v => θ.θ j v * M.f v
  have hmono := vs_effDist_monotoneOn θ j
  have hnn : ∀ u ≤ 1, 0 ≤ G u := fun u hu => effDist_nonneg θ j hu
  have hle1 : ∀ u ≤ 1, G u ≤ 1 := fun u hu => effDist_le_one θ j hu
  have halloc_ivl : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun v => alloc M mech G v * w v) volume c d := by
    intro c d hc0 hcd hd1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have hw_on : IntegrableOn w (Ioc c d) volume := (θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).1
    have hxm : AEStronglyMeasurable (alloc M mech G) (volume.restrict (Ioc c d)) :=
      (alloc_intervalIntegrable M mech G hmono hnn (hcd.trans hd1) hd1).1.aestronglyMeasurable
    refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv1 : v ≤ 1 := hv.2.trans hd1
    have hwnn : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alloc_nonneg M mech G hnn hv1), abs_of_nonneg hwnn]
    exact mul_le_of_le_one_left hwnn (alloc_le_one M mech G hnn hle1 hv1)
  have hpow_ivl : ∀ c d : ℝ, c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun v => (G v) ^ (M.n - 1) * w v) volume c d := by
    intro c d hcd hd1
    have hc : ContinuousOn (fun v => (G v) ^ (M.n - 1)) (uIcc c d) := by
      rw [uIcc_of_le hcd]
      exact ((effDist_continuousOn θ j).mono (fun _ (hv : _ ∈ Icc c d) => hv.2.trans hd1)).pow _
    exact ((θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).continuousOn_mul hc).congr_ae
      (Eventually.of_forall fun v => by ring)
  -- Replace `M.a..1` with `0..1`, then drop `[0, mech.r]` where `alloc = 0`
  have ha_eq_0 : ∫ v in M.a..1, alloc M mech G v * w v = ∫ v in (0 : ℝ)..1, alloc M mech G v * w v := by
    have h0 : ∫ v in (0 : ℝ)..M.a, alloc M mech G v * w v = 0 := by
      have hcongr : ∫ v in (0 : ℝ)..M.a, alloc M mech G v * w v = ∫ _ in (0 : ℝ)..M.a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ v : ℝ ∂volume, v ≠ M.a := by simp [ae_iff]
        filter_upwards [hne] with v hva hmem
        rw [uIoc_of_le M.ha0] at hmem
        dsimp only [w]
        rw [M.hf_below v (lt_of_le_of_ne hmem.2 hva), mul_zero, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (halloc_ivl 0 M.a le_rfl M.ha0 M.ha1.le) (halloc_ivl M.a 1 M.ha0 M.ha1.le le_rfl)
    linarith
  have h0_eq_r : ∫ v in (0 : ℝ)..1, alloc M mech G v * w v = ∫ v in mech.r..1, alloc M mech G v * w v := by
    have h0 : ∫ v in (0 : ℝ)..mech.r, alloc M mech G v * w v = 0 := by
      have hcongr : ∫ v in (0 : ℝ)..mech.r, alloc M mech G v * w v = ∫ _ in (0 : ℝ)..mech.r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ v : ℝ ∂volume, v ≠ mech.r := by simp [ae_iff]
        filter_upwards [hne] with v hvr hmem
        rw [uIoc_of_le mech.hr0] at hmem
        rw [alloc_below_r M mech G (lt_of_le_of_ne hmem.2 hvr), zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (halloc_ivl 0 mech.r le_rfl mech.hr0 mech.hr1) (halloc_ivl mech.r 1 mech.hr0 mech.hr1 le_rfl)
    linarith
  rw [ha_eq_0, h0_eq_r, ← effDist_pow_integral M θ j M.n (by have := M.hn; omega) mech.r mech.hr1]
  congr 1
  -- Show `∫_r^1 (alloc - G^(n-1)) * w = 0` by decomposing into pairwise disjoint pools!
  suffices hdiff0 : ∫ v in mech.r..1, (alloc M mech G v - (G v) ^ (M.n - 1)) * w v = 0 by
    have hsub : (fun v => (alloc M mech G v - (G v) ^ (M.n - 1)) * w v) =
        (fun v => alloc M mech G v * w v - (G v) ^ (M.n - 1) * w v) := by ext v; ring
    rw [hsub, intervalIntegral.integral_sub (halloc_ivl mech.r 1 mech.hr0 mech.hr1 le_rfl)
      (hpow_ivl mech.r 1 mech.hr1 le_rfl)] at hdiff0
    linarith
  -- Decompose `(alloc - G^(n-1)) * w` as the sum of indicators over `mech.pools` (a.e. on `[r, 1]`)
  let poolTerm : Pool → ℝ → ℝ := fun I v =>
    (Ioo I.α I.β).indicator (fun t => (poolAvg M.n (G I.α) (G I.β) - (G t) ^ (M.n - 1)) * w t) v
  have hsum_eq : ∀ v ∈ uIcc mech.r 1,
      (alloc M mech G v - (G v) ^ (M.n - 1)) * w v =
        (mech.pools.map (fun I => poolTerm I v)).sum := by
    intro v hv
    rw [uIcc_of_le mech.hr1] at hv
    by_cases hpool : ∃ I ∈ mech.pools, I.α < v ∧ v < I.β
    · obtain ⟨I, hI, hv1, hv2⟩ := hpool
      rw [alloc_in_pool M mech G hI ⟨hv1, hv2⟩]
      have huniq : ∀ J ∈ mech.pools, J ≠ I → ¬ (J.α < v ∧ v < J.β) := by
        intro J hJ hne ⟨h1, h2⟩
        have hp := mech.hpools_disj
        rw [List.pairwise_iff_getElem] at hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hI
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hJ
        have hik : i ≠ k := fun h => hne (by subst h; rfl)
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · rcases hp i k hi hk hlt with h | h <;> linarith
        · rcases hp k i hk hi hgt with h | h <;> linarith
      -- Show the list sum picks out the unique pool `I` (which appears once since pools are disjoint!)
      have hnodup : mech.pools.Nodup := by
        rw [List.nodup_iff_pairwise_ne]
        refine mech.hpools_disj.imp fun {I₁ I₂} h => ?_
        intro heq; subst heq; rcases h with h | h <;> linarith [I₁.hαβ]
      have hlist_sum : (mech.pools.map (fun J => poolTerm J v)).sum = poolTerm I v := by
        have haux : ∀ (l : List Pool), l.Nodup → (∀ J ∈ l, J ≠ I → poolTerm J v = 0) →
            I ∈ l → (l.map (fun J => poolTerm J v)).sum = poolTerm I v := by
          intro l hnd hzero hmem
          induction l with
          | nil => simp at hmem
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [List.nodup_cons] at hnd
            rcases List.mem_cons.mp hmem with rfl | hmt
            · have ht0 : (t.map (fun J => poolTerm J v)).sum = 0 := by
                apply List.sum_eq_zero
                intro x hx
                obtain ⟨J, hJt, rfl⟩ := List.mem_map.mp hx
                exact hzero J (List.mem_cons_of_mem _ hJt) (fun h => hnd.1 (h ▸ hJt))
              rw [ht0, add_zero]
            · have ha0 : poolTerm a v = 0 :=
                hzero a List.mem_cons_self (fun h => hnd.1 (h ▸ hmt))
              rw [ha0, zero_add]
              exact ih hnd.2 (fun J hJt => hzero J (List.mem_cons_of_mem _ hJt)) hmt
        exact haux mech.pools hnodup (fun J hJ hne => by
          unfold poolTerm; rw [Set.indicator_of_notMem (huniq J hJ hne)]) hI
      rw [hlist_sum]
      unfold poolTerm
      have hv_mem : v ∈ Ioo I.α I.β := ⟨hv1, hv2⟩
      exact (Set.indicator_of_mem hv_mem
        (fun t => (poolAvg M.n (G I.α) (G I.β) - G t ^ (M.n - 1)) * w t)).symm
    · push Not at hpool
      have hoff : ∀ I ∈ mech.pools, ¬ (I.α < v ∧ v < I.β) :=
        fun I hI h => not_le.mpr h.2 (hpool I hI h.1)
      rw [alloc_off_pools M mech G hv.1 hoff, sub_self, zero_mul]
      symm; apply List.sum_eq_zero
      intro x hx
      obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hx
      unfold poolTerm; rw [Set.indicator_of_notMem (hoff I hI)]
  rw [intervalIntegral.integral_congr hsum_eq]
  -- Swap integral with `List.sum` and show each pool term integrates to `0`!
  have hpool_int : ∀ I ∈ mech.pools,
      IntervalIntegrable (poolTerm I) volume mech.r 1 ∧ ∫ v in mech.r..1, poolTerm I v = 0 := by
    intro I hI
    have hIr : mech.r ≤ I.α := (mech.hpools_in I hI).1
    have hI1 : I.β ≤ 1 := (mech.hpools_in I hI).2
    have hIα1 : I.α ≤ 1 := I.hαβ.le.trans hI1
    have hbase : IntervalIntegrable (fun t => (poolAvg M.n (G I.α) (G I.β) - (G t) ^ (M.n - 1)) * w t)
        volume mech.r 1 := by
      have h1 : IntervalIntegrable (fun t => poolAvg M.n (G I.α) (G I.β) * w t) volume mech.r 1 :=
        (θ.mul_f_intervalIntegrable j mech.hr1 le_rfl).const_mul _
      have h2 := hpow_ivl mech.r 1 mech.hr1 le_rfl
      have hrw : (fun t => (poolAvg M.n (G I.α) (G I.β) - (G t) ^ (M.n - 1)) * w t) =
          (fun t => poolAvg M.n (G I.α) (G I.β) * w t - (G t) ^ (M.n - 1) * w t) := by ext t; ring
      rw [hrw]; exact h1.sub h2
    have hind_int : IntervalIntegrable (poolTerm I) volume mech.r 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le mech.hr1]
      exact hbase.1.indicator measurableSet_Ioo
    refine ⟨hind_int, ?_⟩
    rw [intervalIntegral.integral_of_le mech.hr1]
    have hset : ∫ v in Ioc mech.r 1, poolTerm I v =
        ∫ v in Ioo I.α I.β, (poolAvg M.n (G I.α) (G I.β) - (G v) ^ (M.n - 1)) * w v := by
      unfold poolTerm
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      congr 1
      have hinter : Ioc mech.r 1 ∩ Ioo I.α I.β = Ioo I.α I.β := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨⟨lt_of_le_of_lt hIr h.1, h.2.le.trans hI1⟩, h⟩⟩
      rw [hinter]
    rw [hset, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le I.hαβ.le]
    have hrw : (fun v => (poolAvg M.n (G I.α) (G I.β) - (G v) ^ (M.n - 1)) * w v) =
        (fun v => poolAvg M.n (G I.α) (G I.β) * w v - (G v) ^ (M.n - 1) * w v) := by ext v; ring
    rw [hrw, intervalIntegral.integral_sub
        ((θ.mul_f_intervalIntegrable j hIα1 hI1).const_mul _) (hpow_ivl I.α I.β I.hαβ.le hI1),
        intervalIntegral.integral_const_mul, ← effDist_sub θ j hIα1 hI1]
    have hpow_diff : (M.n : ℝ) * ∫ v in I.α..I.β, (G v) ^ (M.n - 1) * w v = (G I.β) ^ M.n - (G I.α) ^ M.n := by
      have h1 : (M.n : ℝ) * ∫ u in I.α..1, (G u) ^ (M.n - 1) * w u = 1 - (G I.α) ^ M.n :=
        effDist_pow_integral M θ j M.n (by have := M.hn; omega) I.α hIα1
      have h2 : (M.n : ℝ) * ∫ u in I.β..1, (G u) ^ (M.n - 1) * w u = 1 - (G I.β) ^ M.n :=
        effDist_pow_integral M θ j M.n (by have := M.hn; omega) I.β hI1
      have hadd := congrArg (fun z => (M.n : ℝ) * z) (intervalIntegral.integral_add_adjacent_intervals
        (hpow_ivl I.α I.β I.hαβ.le hI1) (hpow_ivl I.β 1 hI1 le_rfl))
      linarith
    have hpool_mul : (M.n : ℝ) * (poolAvg M.n (G I.α) (G I.β) * (G I.β - G I.α)) =
        (G I.β) ^ M.n - (G I.α) ^ M.n := by
      unfold poolAvg
      split_ifs with heq
      · rw [heq]; ring
      · have hne : (M.n : ℝ) * (G I.β - G I.α) ≠ 0 :=
          mul_ne_zero M.n_pos_real.ne' (sub_ne_zero.mpr (Ne.symm heq))
        field_simp [M.n_pos_real.ne', sub_ne_zero.mpr (Ne.symm heq)]
    have hn_ne : (M.n : ℝ) ≠ 0 := M.n_pos_real.ne'
    have hmul0 : (M.n : ℝ) * (poolAvg M.n (G I.α) (G I.β) * (G I.β - G I.α) -
        ∫ v in I.α..I.β, (G v) ^ (M.n - 1) * w v) = 0 := by
      rw [mul_sub, hpool_mul, hpow_diff, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left hn_ne
  -- Induct on `mech.pools` to pull out `List.sum`
  have hlist_int : ∀ (l : List Pool),
      (∀ I ∈ l, IntervalIntegrable (poolTerm I) volume mech.r 1) →
      IntervalIntegrable (fun v => (l.map (fun I => poolTerm I v)).sum) volume mech.r 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hl a List.mem_cons_self).add (ih fun I hI => hl I (List.mem_cons_of_mem _ hI))
  have hlist_zero : ∀ (l : List Pool),
      (∀ I ∈ l, IntervalIntegrable (poolTerm I) volume mech.r 1 ∧ ∫ v in mech.r..1, poolTerm I v = 0) →
      ∫ v in mech.r..1, (l.map (fun I => poolTerm I v)).sum = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hl a List.mem_cons_self
      have ht_int := hlist_int t (fun I hI => (hl I (List.mem_cons_of_mem _ hI)).1)
      rw [intervalIntegral.integral_add ha.1 ht_int, ha.2,
          ih (fun I hI => hl I (List.mem_cons_of_mem _ hI)), add_zero]
  exact hlist_zero mech.pools hpool_int

/-- For EVERY `HierarchicalMech` and `VisitStrategy M`, seller revenue lies in `[0, 1]`. -/
lemma sellerRev_mem_Icc (M : Market) (mech : HierarchicalMech)
    (θ : VisitStrategy M) (j : Fin M.m) :
    sellerRev M mech θ j ∈ Icc (0 : ℝ) 1 := by
  let G := effDist M θ j
  let w : ℝ → ℝ := fun v => θ.θ j v * M.f v
  have hmono := vs_effDist_monotoneOn θ j
  have hnn : ∀ u ≤ 1, 0 ≤ G u := fun u hu => effDist_nonneg θ j hu
  have hle1 : ∀ u ≤ 1, G u ≤ 1 := fun u hu => effDist_le_one θ j hu
  have hpay_ivl : IntervalIntegrable (fun v => payment M mech G v * w v) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hw_on : IntegrableOn w (Ioc M.a 1) volume := (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).1
    have hxm : AEStronglyMeasurable (alloc M mech G) (volume.restrict (Ioc M.a 1)) :=
      (alloc_intervalIntegrable M mech G hmono hnn M.ha1.le le_rfl).1.aestronglyMeasurable
    have hsm : AEStronglyMeasurable (surplus M mech G) (volume.restrict (Ioc M.a 1)) :=
      ((surplus_continuousOn M mech G hmono hnn hle1).mono
        (fun _ (hv : _ ∈ Ioc M.a 1) => hv.2)).aestronglyMeasurable measurableSet_Ioc
    have hpm : AEStronglyMeasurable (payment M mech G) (volume.restrict (Ioc M.a 1)) :=
      ((continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul hxm).sub hsm
    refine hw_on.mono' (hpm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hv.1.le, hv.2⟩
    have hpb := payment_bounds_on_unit M mech θ j hv01
    have hwnn : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpb.1, abs_of_nonneg hwnn]
    exact mul_le_of_le_one_left hwnn ((hpb.2.1.trans hpb.2.2).trans (alloc_le_one M mech G hnn hle1 hv.2))
  have halloc_ivl : IntervalIntegrable (fun v => alloc M mech G v * w v) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hw_on : IntegrableOn w (Ioc M.a 1) volume := (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).1
    have hxm : AEStronglyMeasurable (alloc M mech G) (volume.restrict (Ioc M.a 1)) :=
      (alloc_intervalIntegrable M mech G hmono hnn M.ha1.le le_rfl).1.aestronglyMeasurable
    refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hwnn : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alloc_nonneg M mech G hnn hv.2), abs_of_nonneg hwnn]
    exact mul_le_of_le_one_left hwnn (alloc_le_one M mech G hnn hle1 hv.2)
  have hmul : (fun v => payment M mech G v * θ.θ j v * M.f v) = (fun v => payment M mech G v * w v) := by
    ext v; dsimp only [w]; ring
  unfold sellerRev
  rw [show (fun v => payment M mech (effDist M θ j) v * θ.θ j v * M.f v) =
      (fun v => payment M mech G v * w v) from hmul]
  constructor
  · apply mul_nonneg M.n_pos_real.le
    apply intervalIntegral.integral_nonneg M.ha1.le
    intro v hv
    exact mul_nonneg (payment_bounds_on_unit M mech θ j ⟨M.ha0.trans hv.1, hv.2⟩).1
      (mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2))
  · calc (M.n : ℝ) * ∫ v in M.a..1, payment M mech G v * w v
        ≤ (M.n : ℝ) * ∫ v in M.a..1, alloc M mech G v * w v := by
          apply mul_le_mul_of_nonneg_left _ M.n_pos_real.le
          apply intervalIntegral.integral_mono_on M.ha1.le hpay_ivl halloc_ivl
          intro v hv
          have hpb := payment_bounds_on_unit M mech θ j ⟨M.ha0.trans hv.1, hv.2⟩
          exact mul_le_mul_of_nonneg_right (hpb.2.1.trans hpb.2.2)
            (mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2))
      _ = 1 - (G mech.r) ^ M.n := integral_alloc_mul_visit_eq M mech θ j
      _ ≤ 1 := by linarith [pow_nonneg (hnn mech.r mech.hr1) M.n]

/-! ### Section 2.2: Compact Space `KPoolParam K` and Continuous Payoff Formulas -/

/-- Compact space `Δ_K` of `K`-pool hierarchical mechanisms:
`(r, (α_0, β_0), ..., (α_{K-1}, β_{K-1}))` with `0 ≤ r ≤ α_0 ≤ β_0 ≤ ... ≤ α_{K-1} ≤ β_{K-1} ≤ 1`. -/
def KPoolParam (K : ℕ) : Type :=
  {x : ℝ × (Fin K → ℝ × ℝ) //
    0 ≤ x.1 ∧ x.1 ≤ 1 ∧
    (∀ i : Fin K, x.1 ≤ (x.2 i).1 ∧ (x.2 i).1 ≤ (x.2 i).2 ∧ (x.2 i).2 ≤ 1) ∧
    (∀ i j : Fin K, i < j → (x.2 i).2 ≤ (x.2 j).1)}

namespace KPoolParam

variable {K : ℕ}

instance : MetricSpace (KPoolParam K) :=
  inferInstanceAs (MetricSpace {x : ℝ × (Fin K → ℝ × ℝ) //
    0 ≤ x.1 ∧ x.1 ≤ 1 ∧
    (∀ i : Fin K, x.1 ≤ (x.2 i).1 ∧ (x.2 i).1 ≤ (x.2 i).2 ∧ (x.2 i).2 ≤ 1) ∧
    (∀ i j : Fin K, i < j → (x.2 i).2 ≤ (x.2 j).1)})

instance : MeasurableSpace (KPoolParam K) := borel (KPoolParam K)
instance : BorelSpace (KPoolParam K) := ⟨rfl⟩

def r (p : KPoolParam K) : ℝ := p.val.1
def α (p : KPoolParam K) (i : Fin K) : ℝ := (p.val.2 i).1
def β (p : KPoolParam K) (i : Fin K) : ℝ := (p.val.2 i).2

lemma hr0 (p : KPoolParam K) : 0 ≤ p.r := p.property.1
lemma hr1 (p : KPoolParam K) : p.r ≤ 1 := p.property.2.1
lemma hrα (p : KPoolParam K) (i : Fin K) : p.r ≤ p.α i := (p.property.2.2.1 i).1
lemma hαβ (p : KPoolParam K) (i : Fin K) : p.α i ≤ p.β i := (p.property.2.2.1 i).2.1
lemma hβ1 (p : KPoolParam K) (i : Fin K) : p.β i ≤ 1 := (p.property.2.2.1 i).2.2
lemma hα0 (p : KPoolParam K) (i : Fin K) : 0 ≤ p.α i := p.hr0.trans (p.hrα i)
lemma hα1 (p : KPoolParam K) (i : Fin K) : p.α i ≤ 1 := (p.hαβ i).trans (p.hβ1 i)
lemma hβ0 (p : KPoolParam K) (i : Fin K) : 0 ≤ p.β i := (p.hα0 i).trans (p.hαβ i)
lemma hdisj (p : KPoolParam K) {i j : Fin K} (h : i < j) : p.β i ≤ p.α j := p.property.2.2.2 i j h

@[ext]
lemma ext {p q : KPoolParam K} (hr : p.r = q.r)
    (hα : ∀ i, p.α i = q.α i) (hβ : ∀ i, p.β i = q.β i) : p = q := by
  apply Subtype.ext; apply Prod.ext
  · exact hr
  · funext i; exact Prod.ext (hα i) (hβ i)

lemma continuous_r : Continuous (KPoolParam.r (K := K)) :=
  continuous_fst.comp continuous_subtype_val

lemma continuous_α (i : Fin K) : Continuous (fun p : KPoolParam K => p.α i) :=
  continuous_fst.comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

lemma continuous_β (i : Fin K) : Continuous (fun p : KPoolParam K => p.β i) :=
  continuous_snd.comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

instance : Nonempty (KPoolParam K) :=
  ⟨⟨(0, fun _ => (0, 0)), le_rfl, zero_le_one, fun _ => ⟨le_rfl, le_rfl, zero_le_one⟩, fun _ _ _ => le_rfl⟩⟩

instance : CompactSpace (KPoolParam K) := by
  rw [← isCompact_univ_iff]
  have hbox : IsCompact ((Icc (0 : ℝ) 1) ×ˢ Set.univ.pi (fun _ : Fin K => (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1))) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc)
  have hclosed : IsClosed {x : ℝ × (Fin K → ℝ × ℝ) |
      0 ≤ x.1 ∧ x.1 ≤ 1 ∧
      (∀ i : Fin K, x.1 ≤ (x.2 i).1 ∧ (x.2 i).1 ≤ (x.2 i).2 ∧ (x.2 i).2 ≤ 1) ∧
      (∀ i j : Fin K, i < j → (x.2 i).2 ≤ (x.2 j).1)} := by
    have h1 : IsClosed {x : ℝ × (Fin K → ℝ × ℝ) | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {x : ℝ × (Fin K → ℝ × ℝ) | x.1 ≤ 1} := isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {x : ℝ × (Fin K → ℝ × ℝ) |
        ∀ i : Fin K, x.1 ≤ (x.2 i).1 ∧ (x.2 i).1 ≤ (x.2 i).2 ∧ (x.2 i).2 ≤ 1} := by
      have : {x : ℝ × (Fin K → ℝ × ℝ) |
          ∀ i : Fin K, x.1 ≤ (x.2 i).1 ∧ (x.2 i).1 ≤ (x.2 i).2 ∧ (x.2 i).2 ≤ 1} =
          ⋂ i : Fin K, ({x | x.1 ≤ (x.2 i).1} ∩ ({x | (x.2 i).1 ≤ (x.2 i).2} ∩ {x | (x.2 i).2 ≤ 1})) := by
        ext x; simp
      rw [this]
      refine isClosed_iInter fun i => (isClosed_le continuous_fst (continuous_fst.comp ((continuous_apply i).comp continuous_snd))).inter
        ((isClosed_le (continuous_fst.comp ((continuous_apply i).comp continuous_snd))
          (continuous_snd.comp ((continuous_apply i).comp continuous_snd))).inter
         (isClosed_le (continuous_snd.comp ((continuous_apply i).comp continuous_snd)) continuous_const))
    have h4 : IsClosed {x : ℝ × (Fin K → ℝ × ℝ) | ∀ i j : Fin K, i < j → (x.2 i).2 ≤ (x.2 j).1} := by
      have : {x : ℝ × (Fin K → ℝ × ℝ) | ∀ i j : Fin K, i < j → (x.2 i).2 ≤ (x.2 j).1} =
          ⋂ i : Fin K, ⋂ j : Fin K, ⋂ _ : i < j, {x | (x.2 i).2 ≤ (x.2 j).1} := by
        ext x; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_snd.comp ((continuous_apply i).comp continuous_snd))
          (continuous_fst.comp ((continuous_apply j).comp continuous_snd))
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : {x : ℝ × (Fin K → ℝ × ℝ) |
      0 ≤ x.1 ∧ x.1 ≤ 1 ∧
      (∀ i : Fin K, x.1 ≤ (x.2 i).1 ∧ (x.2 i).1 ≤ (x.2 i).2 ∧ (x.2 i).2 ≤ 1) ∧
      (∀ i j : Fin K, i < j → (x.2 i).2 ≤ (x.2 j).1)} ⊆
      (Icc (0 : ℝ) 1) ×ˢ Set.univ.pi (fun _ : Fin K => (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) := by
    intro x hx
    refine ⟨⟨hx.1, hx.2.1⟩, fun i _ => ?_⟩
    have hi := hx.2.2.1 i
    exact ⟨⟨hx.1.trans hi.1, hi.2.1.trans hi.2.2⟩, ⟨(hx.1.trans hi.1).trans hi.2.1, hi.2.2⟩⟩
  exact isCompact_iff_isCompact_univ.mp (hbox.of_isClosed_subset hclosed hsub)

end KPoolParam

/-- Hierarchical mechanism induced by `p : KPoolParam K`, keeping non-degenerate intervals `α_i < β_i`. -/
noncomputable def kPoolMech {K : ℕ} (p : KPoolParam K) : HierarchicalMech where
  r := p.r
  hr0 := p.hr0
  hr1 := p.hr1
  pools := (List.finRange K).filterMap fun i =>
    if h : p.α i < p.β i then some ⟨p.α i, p.β i, h⟩ else none
  hpools_in := by
    intro I hI
    rw [List.mem_filterMap] at hI
    obtain ⟨i, _, hi⟩ := hI
    split_ifs at hi with h
    simp only [Option.some.injEq] at hi
    subst hi; exact ⟨p.hrα i, p.hβ1 i⟩
  hpools_disj := by
    have hlt : (List.finRange K).Pairwise (· < ·) := List.pairwise_lt_finRange K
    refine hlt.filterMap _ ?_
    intro i j hij I hI J hJ
    split_ifs at hI with hi; split_ifs at hJ with hj
    simp only [Option.some.injEq] at hI hJ
    subst hI; subst hJ
    exact Or.inl (p.hdisj hij)

/-- Exact additive decomposition of `alloc M (kPoolMech p) G v` on `[0, 1]` away from endpoints. -/
lemma alloc_kPoolMech_decomp (M : Market) {K : ℕ} (p : KPoolParam K) (G : ℝ → ℝ) (v : ℝ) :
    alloc M (kPoolMech p) G v =
      (if p.r ≤ v then (G v) ^ (M.n - 1) else 0) +
      ∑ i : Fin K, if p.α i < v ∧ v < p.β i then poolAvg M.n (G (p.α i)) (G (p.β i)) - (G v) ^ (M.n - 1) else 0 := by
  by_cases hvr : v < p.r
  · rw [alloc_below_r M (kPoolMech p) G hvr, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hvr)), zero_add]
    symm; apply Finset.sum_eq_zero; intro i _
    exact (ite_eq_right_iff.mpr (fun h => by linarith [p.hrα i, h.1]))
  · push Not at hvr
    rw [ite_eq_left_iff.mpr (fun h => absurd hvr h)]
    by_cases hex : ∃ i : Fin K, p.α i < v ∧ v < p.β i
    · obtain ⟨i₀, h1, h2⟩ := hex
      have hI_mem : (⟨p.α i₀, p.β i₀, h1.trans h2⟩ : Pool) ∈ (kPoolMech p).pools := by
        unfold kPoolMech; simp only [List.mem_filterMap]
        exact ⟨i₀, List.mem_finRange i₀, by simp [h1.trans h2]⟩
      rw [alloc_in_pool M (kPoolMech p) G hI_mem ⟨h1, h2⟩]
      have huniq : ∀ j : Fin K, j ≠ i₀ → ¬ (p.α j < v ∧ v < p.β j) := by
        intro j hne ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [p.hdisj hlt]
        · linarith [p.hdisj hgt]
      rw [Finset.sum_eq_single i₀]
      · simp only [h1, h2, and_self, ↓reduceIte]; ring
      · intro j _ hne; simp [huniq j hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · push Not at hex
      have hoff : ∀ I ∈ (kPoolMech p).pools, ¬ (I.α < v ∧ v < I.β) := by
        intro I hI
        unfold kPoolMech at hI; simp only [List.mem_filterMap] at hI
        obtain ⟨i, _, hi⟩ := hI
        split_ifs at hi with hlt; simp only [Option.some.injEq] at hi; subst hi
        intro ⟨h1, h2⟩; linarith [hex i h1]
      rw [alloc_off_pools M (kPoolMech p) G hvr hoff]
      have hsum0 : ∑ i : Fin K, (if p.α i < v ∧ v < p.β i then
          poolAvg M.n (G (p.α i)) (G (p.β i)) - (G v) ^ (M.n - 1) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        exact ite_eq_right_iff.mpr (fun h => absurd h.2 (not_lt.mpr (hex i h.1)))
      rw [hsum0, add_zero]

/-- Continuous surplus formula for `kPoolMech p` on `[0, 1]`. -/
noncomputable def kPoolSurplusFormula (M : Market) (K : ℕ) (p : KPoolParam K) (G : ℝ → ℝ) (v : ℝ) : ℝ :=
  (∫ u in (min v p.r)..v, (G u) ^ (M.n - 1)) +
    ∑ i : Fin K, ∫ u in (min v (p.α i))..(min v (p.β i)),
      (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1))

/-- Continuous formula for `∫_a^1 alloc(u) * G(u) du` under `kPoolMech p`. -/
noncomputable def kPoolAllocEffFormula (M : Market) (K : ℕ) (p : KPoolParam K) (G : ℝ → ℝ) : ℝ :=
  (∫ u in (max M.a p.r)..1, (G u) ^ M.n) +
    ∑ i : Fin K, ∫ u in (max M.a (p.α i))..(max M.a (p.β i)),
      (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) * G u

/-- Continuous revenue formula for `sellerRev M (kPoolMech p) θ j` purely in terms of `p` and `G`. -/
noncomputable def kPoolRevFormula (M : Market) (K : ℕ) (p : KPoolParam K) (G : ℝ → ℝ) : ℝ :=
  (1 - p.r * (G p.r) ^ M.n - ∫ v in p.r..1, (G v) ^ M.n) +
  (∑ i : Fin K,
    ((M.n : ℝ) * poolAvg M.n (G (p.α i)) (G (p.β i)) *
        (p.β i * G (p.β i) - p.α i * G (p.α i) - ∫ v in (p.α i)..(p.β i), G v) -
      (p.β i * (G (p.β i)) ^ M.n - p.α i * (G (p.α i)) ^ M.n - ∫ v in (p.α i)..(p.β i), (G v) ^ M.n))) -
  (M.n : ℝ) * (kPoolSurplusFormula M K p G 1 - kPoolSurplusFormula M K p G M.a * G M.a -
    kPoolAllocEffFormula M K p G)

private lemma integral_ite_Ioo_eq {a b c d : ℝ} {h : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ u in a..b, (if c < u ∧ u < d then h u else 0) =
      ∫ u in (max a (min b c))..(max a (min b d)), h u := by
  have hle : max a (min b c) ≤ max a (min b d) := max_le_max_left a (min_le_min_left b hcd)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hle]
  have h1 : ∫ u in Ioc a b, (if c < u ∧ u < d then h u else 0) =
      ∫ u in Ioc a b ∩ Ioo c d, h u := by
    rw [← MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => by simp [Set.indicator]
  rw [h1]
  apply MeasureTheory.setIntegral_congr_set
  rcases le_or_gt b c with hbc | hcb
  · have he1 : Ioc a b ∩ Ioo c d = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; linarith
    have he2 : Ioc (max a (min b c)) (max a (min b d)) = ∅ := by
      rw [min_eq_left hbc, min_eq_left (hbc.trans hcd), Ioc_eq_empty (lt_irrefl _)]
    rw [he1, he2]
  · rcases le_or_gt d a with hda | had
    · have he1 : Ioc a b ∩ Ioo c d = ∅ := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; linarith
      have he2 : Ioc (max a (min b c)) (max a (min b d)) = ∅ := by
        rw [max_eq_left ((min_le_right b c).trans (hcd.trans hda)),
            max_eq_left ((min_le_right b d).trans hda), Ioc_eq_empty (lt_irrefl _)]
      rw [he1, he2]
    · have hL : max a (min b c) = max a c := by rw [min_eq_right hcb.le]
      have hR : max a (min b d) = min b d := by rw [max_eq_right (le_min hab had.le)]
      rw [hL, hR]
      have hsub1 : (Ioc a b ∩ Ioo c d) \ Ioc (max a c) (min b d) = ∅ := by
        ext u; simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioc, mem_Ioo, max_lt_iff, le_min_iff,
          mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hnot⟩
        exact hnot ⟨⟨h1, h3⟩, ⟨h2, h4.le⟩⟩
      have hsub2 : Ioc (max a c) (min b d) \ (Ioc a b ∩ Ioo c d) ⊆ {min b d} := by
        intro u hu
        simp only [Set.mem_sdiff, mem_Ioc, max_lt_iff, le_min_iff, mem_inter_iff, mem_Ioo,
          mem_singleton_iff] at hu ⊢
        by_contra hne
        have hlt : u < min b d := lt_of_le_of_ne (le_min hu.1.2.1 hu.1.2.2) hne
        exact hu.2 ⟨⟨hu.1.1.1, hu.1.2.1⟩, ⟨hu.1.1.2, (lt_min_iff.mp hlt).2⟩⟩
      rw [ae_eq_set]
      exact ⟨by rw [hsub1]; simp, measure_mono_null hsub2 (by simp)⟩

private lemma integral_ite_Ici_eq {a b c : ℝ} {h : ℝ → ℝ} (hab : a ≤ b) :
    ∫ u in a..b, (if c ≤ u then h u else 0) = ∫ u in (max a (min b c))..b, h u := by
  have hle : max a (min b c) ≤ b := max_le hab (min_le_left b c)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hle]
  have h1 : ∫ u in Ioc a b, (if c ≤ u then h u else 0) = ∫ u in Ioc a b ∩ Ici c, h u := by
    rw [← MeasureTheory.setIntegral_indicator measurableSet_Ici]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => by simp [Set.indicator]
  rw [h1]
  apply MeasureTheory.setIntegral_congr_set
  rcases le_or_gt b c with hbc | hcb
  · have hsub1 : Ioc (max a (min b c)) b = ∅ := by
      rw [min_eq_left hbc, max_eq_right hab, Ioc_eq_empty (lt_irrefl _)]
    have hsub2 : (Ioc a b ∩ Ici c) \ ∅ ⊆ {b} := by
      intro u hu
      simp only [Set.sdiff_empty, mem_inter_iff, mem_Ioc, mem_Ici, mem_singleton_iff] at hu ⊢
      linarith [hu.1.2, hu.2, hbc]
    rw [hsub1, ae_eq_set]
    exact ⟨measure_mono_null hsub2 (by simp), by simp⟩
  · rw [min_eq_right hcb.le, ae_eq_set]
    have hsub1 : (Ioc a b ∩ Ici c) \ Ioc (max a c) b ⊆ {max a c} := by
      intro u hu
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioc, mem_Ici, max_lt_iff, mem_singleton_iff] at hu ⊢
      have hge : max a c ≤ u := max_le hu.1.1.1.le hu.1.2
      by_contra hne
      have hgt := lt_of_le_of_ne hge (Ne.symm hne)
      exact hu.2 ⟨max_lt_iff.mp hgt, hu.1.1.2⟩
    have hsub2 : Ioc (max a c) b \ (Ioc a b ∩ Ici c) = ∅ := by
      ext u; simp only [Set.mem_sdiff, mem_Ioc, max_lt_iff, mem_inter_iff, mem_Ici,
        mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨h1, h2⟩, h3⟩, hnot⟩
      exact hnot ⟨⟨h1, h3⟩, h2.le⟩
    exact ⟨measure_mono_null hsub1 (by simp), by rw [hsub2]; simp⟩

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have heq : (fun u => ∑ j ∈ insert i t, f j u) = fun u => f i u + ∑ j ∈ t, f j u := by
      ext u; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Exact surplus identity for `kPoolMech p` on `[0, 1]`. -/
lemma surplus_kPoolMech_eq (M : Market) {K : ℕ} (p : KPoolParam K) (θ : VisitStrategy M)
    (j : Fin M.m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    surplus M (kPoolMech p) (effDist M θ j) v = kPoolSurplusFormula M K p (effDist M θ j) v := by
  let G := effDist M θ j
  have hGc : ContinuousOn G (Icc 0 v) := (effDist_continuousOn θ j).mono (fun _ hu => hu.2.trans hv.2)
  have h1 : IntervalIntegrable (fun u => if p.r ≤ u then (G u) ^ (M.n - 1) else 0) volume 0 v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1]
    have hi : IntegrableOn (fun u => (G u) ^ (M.n - 1)) (Ioc 0 v) volume :=
      ((hGc.pow _).intervalIntegrable_of_Icc hv.1).1
    have heq : (fun u => if p.r ≤ u then (G u) ^ (M.n - 1) else 0) =
        (Ici p.r).indicator (fun u => (G u) ^ (M.n - 1)) := by ext u; simp [Set.indicator]
    rw [heq]; exact hi.indicator measurableSet_Ici
  have h2 : ∀ i : Fin K, IntervalIntegrable
      (fun u => if p.α i < u ∧ u < p.β i then poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1) else 0)
      volume 0 v := fun i => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1]
    have hi : IntegrableOn (fun u => poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) (Ioc 0 v) volume :=
      ((continuousOn_const.sub (hGc.pow _)).intervalIntegrable_of_Icc hv.1).1
    have heq : (fun u => if p.α i < u ∧ u < p.β i then
          poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1) else 0) =
        (Ioo (p.α i) (p.β i)).indicator (fun u => poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) := by
      ext u; simp [Set.indicator]
    rw [heq]; exact hi.indicator measurableSet_Ioo
  unfold surplus kPoolSurplusFormula
  have hcongr : ∫ u in (0 : ℝ)..v, alloc M (kPoolMech p) G u =
      ∫ u in (0 : ℝ)..v, ((if p.r ≤ u then (G u) ^ (M.n - 1) else 0) +
        ∑ i : Fin K, if p.α i < u ∧ u < p.β i then
          poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1) else 0) :=
    intervalIntegral.integral_congr fun u _ => alloc_kPoolMech_decomp M p G u
  have h2sum : IntervalIntegrable (fun u => ∑ i : Fin K, if p.α i < u ∧ u < p.β i then
      poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1) else 0) volume 0 v :=
    intervalIntegrable_finset_sum' Finset.univ fun i _ => h2 i
  change ∫ u in (0 : ℝ)..v, alloc M (kPoolMech p) G u = _
  rw [hcongr, intervalIntegral.integral_add h1 h2sum,
      intervalIntegral.integral_finsetSum (fun i _ => h2 i), integral_ite_Ici_eq hv.1]
  have hmr : max (0 : ℝ) (min v p.r) = min v p.r := max_eq_right (le_min hv.1 p.hr0)
  rw [hmr]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_ite_Ioo_eq hv.1 (p.hαβ i),
      max_eq_right (le_min hv.1 (p.hα0 i)), max_eq_right (le_min hv.1 (p.hβ0 i))]

/-- Exact `∫_a^1 alloc * G` identity for `kPoolMech p`. -/
lemma integral_alloc_eff_kPoolMech_eq (M : Market) {K : ℕ} (p : KPoolParam K) (θ : VisitStrategy M)
    (j : Fin M.m) :
    ∫ u in M.a..1, alloc M (kPoolMech p) (effDist M θ j) u * effDist M θ j u =
      kPoolAllocEffFormula M K p (effDist M θ j) := by
  let G := effDist M θ j
  have hGc : ContinuousOn G (Icc M.a 1) := (effDist_continuousOn θ j).mono Icc_subset_Iic_self
  have hpow_mul : ∀ u, (G u) ^ (M.n - 1) * G u = (G u) ^ M.n := fun u => by
    have hn1 : M.n = (M.n - 1) + 1 := by have := M.hn; omega
    conv_rhs => rw [hn1, pow_succ]
  have h1 : IntervalIntegrable (fun u => if p.r ≤ u then (G u) ^ M.n else 0) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hi : IntegrableOn (fun u => (G u) ^ M.n) (Ioc M.a 1) volume :=
      ((hGc.pow _).intervalIntegrable_of_Icc M.ha1.le).1
    have heq : (fun u => if p.r ≤ u then (G u) ^ M.n else 0) = (Ici p.r).indicator (fun u => (G u) ^ M.n) := by
      ext u; simp [Set.indicator]
    rw [heq]; exact hi.indicator measurableSet_Ici
  have h2 : ∀ i : Fin K, IntervalIntegrable
      (fun u => if p.α i < u ∧ u < p.β i then
        (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) * G u else 0)
      volume M.a 1 := fun i => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hi : IntegrableOn (fun u => (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) * G u)
        (Ioc M.a 1) volume :=
      (((continuousOn_const.sub (hGc.pow _)).mul hGc).intervalIntegrable_of_Icc M.ha1.le).1
    have heq : (fun u => if p.α i < u ∧ u < p.β i then
          (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) * G u else 0) =
        (Ioo (p.α i) (p.β i)).indicator
          (fun u => (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) * G u) := by
      ext u; simp [Set.indicator]
    rw [heq]; exact hi.indicator measurableSet_Ioo
  have hcongr : ∫ u in M.a..1, alloc M (kPoolMech p) G u * G u =
      ∫ u in M.a..1, ((if p.r ≤ u then (G u) ^ M.n else 0) +
        ∑ i : Fin K, if p.α i < u ∧ u < p.β i then
          (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) * G u else 0) := by
    apply intervalIntegral.integral_congr
    intro u _; dsimp only
    rw [alloc_kPoolMech_decomp M p G u, add_mul, Finset.sum_mul]
    congr 1
    · split_ifs <;> simp [hpow_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
  have h2sum : IntervalIntegrable (fun u => ∑ i : Fin K, if p.α i < u ∧ u < p.β i then
      (poolAvg M.n (G (p.α i)) (G (p.β i)) - (G u) ^ (M.n - 1)) * G u else 0) volume M.a 1 :=
    intervalIntegrable_finset_sum' Finset.univ fun i _ => h2 i
  unfold kPoolAllocEffFormula
  change ∫ u in M.a..1, alloc M (kPoolMech p) G u * G u = _
  rw [hcongr, intervalIntegral.integral_add h1 h2sum,
      intervalIntegral.integral_finsetSum (fun i _ => h2 i), integral_ite_Ici_eq M.ha1.le,
      min_eq_right p.hr1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_ite_Ioo_eq M.ha1.le (p.hαβ i), min_eq_right (p.hα1 i), min_eq_right (p.hβ1 i)]

/-- **Exact Continuous Revenue Identity for `kPoolMech p`**:
`sellerRev M (kPoolMech p) θ j = kPoolRevFormula M K p (effDist M θ j)`. -/
theorem sellerRev_kPoolMech_eq (M : Market) {K : ℕ} (p : KPoolParam K)
    (θ : VisitStrategy M) (j : Fin M.m) :
    sellerRev M (kPoolMech p) θ j = kPoolRevFormula M K p (effDist M θ j) := by
  let G := effDist M θ j
  let w : ℝ → ℝ := fun v => θ.θ j v * M.f v
  have hmono := vs_effDist_monotoneOn θ j
  have hnn : ∀ u ≤ 1, 0 ≤ G u := fun u hu => effDist_nonneg θ j hu
  have hle1 : ∀ u ≤ 1, G u ≤ 1 := fun u hu => effDist_le_one θ j hu
  have hvx_ivl : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun v => v * alloc M (kPoolMech p) G v * w v) volume c d := by
    intro c d hc0 hcd hd1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have hw_on : IntegrableOn w (Ioc c d) volume := (θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).1
    have hxm : AEStronglyMeasurable (alloc M (kPoolMech p) G) (volume.restrict (Ioc c d)) :=
      (alloc_intervalIntegrable M (kPoolMech p) G hmono hnn (hcd.trans hd1) hd1).1.aestronglyMeasurable
    refine hw_on.mono' (((continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul hxm).mul
      hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv0 : 0 ≤ v := hc0.trans hv.1.le
    have hv1 : v ≤ 1 := hv.2.trans hd1
    have hxnn := alloc_nonneg M (kPoolMech p) G hnn hv1
    have hxle := alloc_le_one M (kPoolMech p) G hnn hle1 hv1
    have hwnn : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_nonneg hxnn, abs_of_nonneg hwnn]
    have h1 : v * alloc M (kPoolMech p) G v ≤ 1 := by nlinarith
    nlinarith
  have hs_ivl : IntervalIntegrable (fun v => surplus M (kPoolMech p) G v * w v) volume M.a 1 := by
    have hsc : ContinuousOn (surplus M (kPoolMech p) G) (uIcc M.a 1) := by
      rw [uIcc_of_le M.ha1.le]
      exact (surplus_continuousOn M (kPoolMech p) G hmono hnn hle1).mono Icc_subset_Iic_self
    exact ((θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).continuousOn_mul hsc).congr_ae
      (Eventually.of_forall fun v => by ring)
  -- Split `sellerRev = n * ∫_a^1 v * alloc * w - n * ∫_a^1 surplus * w`
  have hrev_split : sellerRev M (kPoolMech p) θ j =
      (M.n : ℝ) * (∫ v in M.a..1, v * alloc M (kPoolMech p) G v * w v) -
      (M.n : ℝ) * (∫ v in M.a..1, surplus M (kPoolMech p) G v * w v) := by
    unfold sellerRev
    have hrw : (fun v => payment M (kPoolMech p) G v * θ.θ j v * M.f v) =
        (fun v => v * alloc M (kPoolMech p) G v * w v - surplus M (kPoolMech p) G v * w v) := by
      ext v; unfold payment; dsimp only [w]; ring
    change (M.n : ℝ) * ∫ v in M.a..1, payment M (kPoolMech p) G v * θ.θ j v * M.f v = _
    rw [hrw, intervalIntegral.integral_sub (hvx_ivl M.a 1 M.ha0 M.ha1.le le_rfl) hs_ivl, mul_sub]
  -- Second term via `integral_surplus_mul_visit_eq`
  have hterm2 : ∫ v in M.a..1, surplus M (kPoolMech p) G v * w v =
      kPoolSurplusFormula M K p G 1 - kPoolSurplusFormula M K p G M.a * G M.a -
        kPoolAllocEffFormula M K p G := by
    rw [integral_surplus_mul_visit_eq M (kPoolMech p) θ j,
        surplus_kPoolMech_eq M p θ j ⟨zero_le_one, le_rfl⟩,
        surplus_kPoolMech_eq M p θ j ⟨M.ha0, M.ha1.le⟩,
        integral_alloc_eff_kPoolMech_eq M p θ j]
  -- First term: replace `M.a..1` with `p.r..1`, then apply `alloc_kPoolMech_decomp`
  have hterm1_r : ∫ v in M.a..1, v * alloc M (kPoolMech p) G v * w v =
      ∫ v in p.r..1, v * alloc M (kPoolMech p) G v * w v := by
    have h0a : ∫ v in (0 : ℝ)..M.a, v * alloc M (kPoolMech p) G v * w v = 0 := by
      have hc : ∫ v in (0 : ℝ)..M.a, v * alloc M (kPoolMech p) G v * w v = ∫ _ in (0 : ℝ)..M.a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ v : ℝ ∂volume, v ≠ M.a := by simp [ae_iff]
        filter_upwards [hne] with v hva hmem
        rw [uIoc_of_le M.ha0] at hmem; dsimp only [w]
        rw [M.hf_below v (lt_of_le_of_ne hmem.2 hva), mul_zero, mul_zero]
      rw [hc, intervalIntegral.integral_zero]
    have h0r : ∫ v in (0 : ℝ)..p.r, v * alloc M (kPoolMech p) G v * w v = 0 := by
      have hc : ∫ v in (0 : ℝ)..p.r, v * alloc M (kPoolMech p) G v * w v = ∫ _ in (0 : ℝ)..p.r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ v : ℝ ∂volume, v ≠ p.r := by simp [ae_iff]
        filter_upwards [hne] with v hvr hmem
        rw [uIoc_of_le p.hr0] at hmem
        rw [alloc_below_r M (kPoolMech p) G (lt_of_le_of_ne hmem.2 hvr), mul_zero, zero_mul]
      rw [hc, intervalIntegral.integral_zero]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hvx_ivl 0 M.a le_rfl M.ha0 M.ha1.le) (hvx_ivl M.a 1 M.ha0 M.ha1.le le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hvx_ivl 0 p.r le_rfl p.hr0 p.hr1) (hvx_ivl p.r 1 p.hr0 p.hr1 le_rfl)
    linarith
  have hvpow_ivl : ∀ c d : ℝ, c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun v => v * (G v) ^ (M.n - 1) * w v) volume c d := by
    intro c d hcd hd1
    have hc : ContinuousOn (fun v => v * (G v) ^ (M.n - 1)) (uIcc c d) := by
      rw [uIcc_of_le hcd]
      exact continuousOn_id.mul (((effDist_continuousOn θ j).mono (fun _ (hv : _ ∈ Icc c d) => hv.2.trans hd1)).pow _)
    exact ((θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).continuousOn_mul hc).congr_ae
      (Eventually.of_forall fun v => by ring)
  have hvw_ivl : ∀ c d : ℝ, c ≤ d → d ≤ 1 → IntervalIntegrable (fun v => v * w v) volume c d := by
    intro c d hcd hd1
    exact ((θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).continuousOn_mul continuousOn_id).congr_ae
      (Eventually.of_forall fun v => by simp only [id_eq]; ring)
  have hterm1_eq : (M.n : ℝ) * ∫ v in p.r..1, v * alloc M (kPoolMech p) G v * w v =
      (1 - p.r * (G p.r) ^ M.n - ∫ v in p.r..1, (G v) ^ M.n) +
      ∑ i : Fin K,
        ((M.n : ℝ) * poolAvg M.n (G (p.α i)) (G (p.β i)) *
            (p.β i * G (p.β i) - p.α i * G (p.α i) - ∫ v in (p.α i)..(p.β i), G v) -
          (p.β i * (G (p.β i)) ^ M.n - p.α i * (G (p.α i)) ^ M.n - ∫ v in (p.α i)..(p.β i), (G v) ^ M.n)) := by
    let term : Fin K → ℝ → ℝ := fun i v =>
      (Ioo (p.α i) (p.β i)).indicator
        (fun t => (poolAvg M.n (G (p.α i)) (G (p.β i)) * (t * w t) - t * (G t) ^ (M.n - 1) * w t)) v
    have hterm_ivl : ∀ i : Fin K, IntervalIntegrable (term i) volume p.r 1 := fun i => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.hr1]
      exact (((hvw_ivl p.r 1 p.hr1 le_rfl).const_mul _).sub (hvpow_ivl p.r 1 p.hr1 le_rfl)).1.indicator
        measurableSet_Ioo
    have hcongr : ∫ v in p.r..1, v * alloc M (kPoolMech p) G v * w v =
        ∫ v in p.r..1, (v * (G v) ^ (M.n - 1) * w v + ∑ i : Fin K, term i v) := by
      apply intervalIntegral.integral_congr
      intro v hv; rw [uIcc_of_le p.hr1] at hv; dsimp only
      rw [alloc_kPoolMech_decomp M p G v, ite_eq_left_iff.mpr (fun h => absurd hv.1 h),
          mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [term]
      by_cases hmem : p.α i < v ∧ v < p.β i
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), Set.indicator_of_mem (hmem : v ∈ Ioo (p.α i) (p.β i))]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem), Set.indicator_of_notMem (hmem : v ∉ Ioo (p.α i) (p.β i))]; ring
    have htermsum : IntervalIntegrable (fun v => ∑ i : Fin K, term i v) volume p.r 1 :=
      intervalIntegrable_finset_sum' Finset.univ fun i _ => hterm_ivl i
    rw [hcongr, intervalIntegral.integral_add (hvpow_ivl p.r 1 p.hr1 le_rfl) htermsum,
        intervalIntegral.integral_finsetSum (fun i _ => hterm_ivl i),
        mul_add, effDist_ibp_top M θ j p.hr1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le p.hr1]
    have hset : ∫ v in Ioc p.r 1, term i v =
        ∫ v in Ioo (p.α i) (p.β i),
          (poolAvg M.n (G (p.α i)) (G (p.β i)) * (v * w v) - v * (G v) ^ (M.n - 1) * w v) := by
      dsimp only [term]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
      have hinter : Ioc p.r 1 ∩ Ioo (p.α i) (p.β i) = Ioo (p.α i) (p.β i) := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨⟨lt_of_le_of_lt (p.hrα i) h.1, h.2.le.trans (p.hβ1 i)⟩, h⟩⟩
      rw [hinter]
    rw [hset, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (p.hαβ i),
        intervalIntegral.integral_sub
          ((hvw_ivl (p.α i) (p.β i) (p.hαβ i) (p.hβ1 i)).const_mul _)
          (hvpow_ivl (p.α i) (p.β i) (p.hαβ i) (p.hβ1 i)),
        intervalIntegral.integral_const_mul, mul_sub]
    have hibp1 : ∫ v in (p.α i)..(p.β i), v * w v =
        p.β i * G (p.β i) - p.α i * G (p.α i) - ∫ v in (p.α i)..(p.β i), G v := by
      have ha : ∫ v in (p.α i)..1, v * w v = 1 - p.α i * G (p.α i) - ∫ v in (p.α i)..1, G v :=
        effDist_ibp_one M θ j (p.hα1 i)
      have hb : ∫ v in (p.β i)..1, v * w v = 1 - p.β i * G (p.β i) - ∫ v in (p.β i)..1, G v :=
        effDist_ibp_one M θ j (p.hβ1 i)
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        (hvw_ivl (p.α i) (p.β i) (p.hαβ i) (p.hβ1 i)) (hvw_ivl (p.β i) 1 (p.hβ1 i) le_rfl)
      have haddG := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume)
        (((effDist_continuousOn θ j).mono (fun _ (hv : _ ∈ Icc (p.α i) (p.β i)) => hv.2.trans (p.hβ1 i))).intervalIntegrable_of_Icc (p.hαβ i))
        (((effDist_continuousOn θ j).mono (fun _ (hv : _ ∈ Icc (p.β i) 1) => hv.2)).intervalIntegrable_of_Icc (p.hβ1 i))
      linarith
    have hibpn : (M.n : ℝ) * ∫ v in (p.α i)..(p.β i), v * (G v) ^ (M.n - 1) * w v =
        p.β i * (G (p.β i)) ^ M.n - p.α i * (G (p.α i)) ^ M.n - ∫ v in (p.α i)..(p.β i), (G v) ^ M.n := by
      have ha : (M.n : ℝ) * ∫ v in (p.α i)..1, v * (G v) ^ (M.n - 1) * w v =
          1 - p.α i * (G (p.α i)) ^ M.n - ∫ v in (p.α i)..1, (G v) ^ M.n :=
        effDist_ibp_top M θ j (p.hα1 i)
      have hb : (M.n : ℝ) * ∫ v in (p.β i)..1, v * (G v) ^ (M.n - 1) * w v =
          1 - p.β i * (G (p.β i)) ^ M.n - ∫ v in (p.β i)..1, (G v) ^ M.n :=
        effDist_ibp_top M θ j (p.hβ1 i)
      have hadd1 := congrArg (fun z => (M.n : ℝ) * z) (intervalIntegral.integral_add_adjacent_intervals
        (hvpow_ivl (p.α i) (p.β i) (p.hαβ i) (p.hβ1 i)) (hvpow_ivl (p.β i) 1 (p.hβ1 i) le_rfl))
      have haddG : (∫ x in (p.α i)..(p.β i), (G x) ^ M.n) +
          (∫ x in (p.β i)..1, (G x) ^ M.n) = ∫ x in (p.α i)..1, (G x) ^ M.n :=
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((((effDist_continuousOn θ j).mono (fun _ (hv : _ ∈ Icc (p.α i) (p.β i)) => hv.2.trans (p.hβ1 i))).pow M.n).intervalIntegrable_of_Icc (p.hαβ i))
          ((((effDist_continuousOn θ j).mono (fun _ (hv : _ ∈ Icc (p.β i) 1) => hv.2)).pow M.n).intervalIntegrable_of_Icc (p.hβ1 i))
      linarith
    rw [hibp1, hibpn]; ring
  unfold kPoolRevFormula
  rw [hrev_split, hterm1_r, hterm1_eq, hterm2]

/-! ### Section 2.3: Continuity of `kPool` Formulas, Arzelà–Ascoli, and Closed Graph of `srPayoffConv` -/

private lemma tendsto_finset_sum' {α ι E : Type*} {l : Filter α}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} {a : ι → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- General convergence of variable-endpoint interval integrals under uniform convergence of integrands. -/
private lemma tendsto_intervalIntegral_unif
    {as bs : ℕ → ℝ} {a₀ b₀ : ℝ} {hs : ℕ → ℝ → ℝ} {h₀ : ℝ → ℝ} {C : ℝ}
    (ha : Tendsto as atTop (𝓝 a₀)) (hb : Tendsto bs atTop (𝓝 b₀))
    (ha_mem : ∀ k, as k ∈ Icc (0 : ℝ) 1) (hb_mem : ∀ k, bs k ∈ Icc (0 : ℝ) 1)
    (ha₀ : a₀ ∈ Icc (0 : ℝ) 1) (hb₀ : b₀ ∈ Icc (0 : ℝ) 1)
    (hcont : ∀ k, ContinuousOn (hs k) (Icc (0 : ℝ) 1)) (hcont₀ : ContinuousOn h₀ (Icc (0 : ℝ) 1))
    (hCpos : 0 < C) (hbd : ∀ k, ∀ v ∈ Icc (0 : ℝ) 1, |hs k v| ≤ C)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1, |hs k v - h₀ v| ≤ ε) :
    Tendsto (fun k => ∫ v in (as k)..(bs k), hs k v) atTop (𝓝 (∫ v in a₀..b₀, h₀ v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ha) (ε / (3 * C)) (div_pos hε (by positivity))
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hb) (ε / (3 * C)) (div_pos hε (by positivity))
  obtain ⟨N₃, hN₃⟩ := hunif (ε / 4) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), fun k hk => ?_⟩
  have hk1 := hN₁ k (le_trans (le_max_left _ _) hk)
  have hk2 := hN₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  have hk3 := hN₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
  have hi_k : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (hs k) volume x y := fun x y hx hy =>
    ((hcont k).mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hi_0 : IntervalIntegrable h₀ volume a₀ b₀ :=
    (hcont₀.mono (uIcc_subset_Icc ha₀ hb₀)).intervalIntegrable
  have hsplit : (∫ v in (as k)..(bs k), hs k v) - (∫ v in a₀..b₀, h₀ v) =
      (∫ v in (as k)..a₀, hs k v) + (∫ v in b₀..(bs k), hs k v) +
      (∫ v in a₀..b₀, (hs k v - h₀ v)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_k (as k) a₀ (ha_mem k) ha₀) (hi_k a₀ (bs k) ha₀ (hb_mem k))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_k a₀ b₀ ha₀ hb₀) (hi_k b₀ (bs k) hb₀ (hb_mem k))
    have h3 := intervalIntegral.integral_sub (hi_k a₀ b₀ ha₀ hb₀) hi_0
    linarith
  rw [Real.dist_eq, hsplit]
  have hB1 : |∫ v in (as k)..a₀, hs k v| ≤ C * |a₀ - as k| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
      (a := as k) (b := a₀) (f := hs k) (fun v hv => by
        rw [Real.norm_eq_abs]
        exact hbd k v (uIcc_subset_Icc (ha_mem k) ha₀ (uIoc_subset_uIcc hv)))
  have hB2 : |∫ v in b₀..(bs k), hs k v| ≤ C * |bs k - b₀| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
      (a := b₀) (b := bs k) (f := hs k) (fun v hv => by
        rw [Real.norm_eq_abs]
        exact hbd k v (uIcc_subset_Icc hb₀ (hb_mem k) (uIoc_subset_uIcc hv)))
  have hB3 : |∫ v in a₀..b₀, (hs k v - h₀ v)| ≤ (ε / 4) * |b₀ - a₀| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 4)
      (a := a₀) (b := b₀) (f := fun v => hs k v - h₀ v) (fun v hv => by
        rw [Real.norm_eq_abs]
        exact hk3 v (uIcc_subset_Icc ha₀ hb₀ (uIoc_subset_uIcc hv)))
  rw [Real.dist_eq, abs_sub_comm] at hk1
  rw [Real.dist_eq] at hk2
  have hlt1 : C * |a₀ - as k| < ε / 3 := by
    have := mul_lt_mul_of_pos_left hk1 hCpos
    have hsimp : C * (ε / (3 * C)) = ε / 3 := by field_simp [hCpos.ne']
    linarith
  have hlt2 : C * |bs k - b₀| < ε / 3 := by
    have := mul_lt_mul_of_pos_left hk2 hCpos
    have hsimp : C * (ε / (3 * C)) = ε / 3 := by field_simp [hCpos.ne']
    linarith
  have hba1 : |b₀ - a₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha₀.1, ha₀.2, hb₀.1, hb₀.2]
  have hlt3 : (ε / 4) * |b₀ - a₀| < ε / 3 := by nlinarith
  have htri1 := abs_add_le ((∫ v in (as k)..a₀, hs k v) + (∫ v in b₀..(bs k), hs k v))
    (∫ v in a₀..b₀, (hs k v - h₀ v))
  have htri2 := abs_add_le (∫ v in (as k)..a₀, hs k v) (∫ v in b₀..(bs k), hs k v)
  linarith

/-- Uniform convergence of `kPoolSurplusFormula M K (ps k) (extendUnitI (Gs k))` on `[0, 1]`. -/
private lemma tendsto_kPoolSurplusFormula_unif (M : Market) (K : ℕ)
    {ps : ℕ → KPoolParam K} {p₀ : KPoolParam K}
    {Gs : ℕ → C(UnitI, ℝ)} {G₀ : C(UnitI, ℝ)}
    (hp : Tendsto ps atTop (𝓝 p₀))
    (hGs : ∀ k, Gs k ∈ EffDistSet M) (hG₀ : G₀ ∈ EffDistSet M)
    (hG : Tendsto Gs atTop (𝓝 G₀)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1,
      |kPoolSurplusFormula M K (ps k) (extendUnitI (Gs k)) v -
        kPoolSurplusFormula M K p₀ (extendUnitI G₀) v| < ε := by
  have hpow_lip : ∀ (m : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |x ^ m - y ^ m| ≤ (m : ℝ) * |x - y| := by
    intro m x y hx0' hx1' hy0' hy1'
    induction m with
    | zero => simp
    | succ d ih =>
      have hid : x ^ (d + 1) - y ^ (d + 1) = (x - y) * x ^ d + y * (x ^ d - y ^ d) := by ring
      rw [hid]
      have hxd : |x ^ d| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hx0' d)]; exact pow_le_one₀ hx0' hx1'
      have hyabs : |y| ≤ 1 := by rwa [abs_of_nonneg hy0']
      calc |(x - y) * x ^ d + y * (x ^ d - y ^ d)|
          ≤ |(x - y) * x ^ d| + |y * (x ^ d - y ^ d)| := abs_add_le _ _
        _ = |x - y| * |x ^ d| + |y| * |x ^ d - y ^ d| := by rw [abs_mul, abs_mul]
        _ ≤ |x - y| * 1 + 1 * ((d : ℝ) * |x - y|) :=
            add_le_add (mul_le_mul_of_nonneg_left hxd (abs_nonneg _))
              (mul_le_mul hyabs ih (abs_nonneg _) zero_le_one)
        _ = ((d + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring
  have hpow_unif : ∀ m : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ Icc (0 : ℝ) 1,
      |(extendUnitI (Gs k) u) ^ m - (extendUnitI G₀ u) ^ m| ≤ ε := by
    intro m ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hG) (ε / ((m : ℝ) + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun k hk u hu => ?_⟩
    have hm1 := extendUnitI_mem_Icc (hGs k) hu
    have hm0 := extendUnitI_mem_Icc hG₀ hu
    have hx0 : 0 ≤ extendUnitI (Gs k) u := (M.F_mem_Icc_Iic hu.2).1.trans hm1.1
    have hy0 : 0 ≤ extendUnitI G₀ u := (M.F_mem_Icc_Iic hu.2).1.trans hm0.1
    have hdist : |extendUnitI (Gs k) u - extendUnitI G₀ u| ≤ dist (Gs k) G₀ :=
      extendUnitI_dist_le (Gs k) G₀ u
    calc |(extendUnitI (Gs k) u) ^ m - (extendUnitI G₀ u) ^ m|
        ≤ (m : ℝ) * |extendUnitI (Gs k) u - extendUnitI G₀ u| := hpow_lip m hx0 hm1.2 hy0 hm0.2
      _ ≤ ((m : ℝ) + 1) * dist (Gs k) G₀ :=
          mul_le_mul (by linarith) hdist (abs_nonneg _) (by positivity)
      _ ≤ ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hN k hk).le (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have heval_lim : ∀ {vs : ℕ → ℝ} {v₀ : ℝ}, Tendsto vs atTop (𝓝 v₀) →
      Tendsto (fun k => extendUnitI (Gs k) (vs k)) atTop (𝓝 (extendUnitI G₀ v₀)) := by
    intro vs v₀ hv
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG) (ε / 2) (half_pos hε)
    have hcont0 : Continuous (extendUnitI G₀) :=
      G₀.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ((hcont0.tendsto v₀).comp hv)) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have h1 : dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) ≤ dist (Gs k) G₀ := by
      rw [Real.dist_eq]; exact extendUnitI_dist_le (Gs k) G₀ (vs k)
    calc dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ v₀)
        ≤ dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) +
          dist (extendUnitI G₀ (vs k)) (extendUnitI G₀ v₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 (hN₁ k (le_trans (le_max_left _ _) hk)))
          (hN₂ k (le_trans (le_max_right _ _) hk))
      _ = ε := add_halves ε
  have hpool_cont : Continuous (fun q : ℝ × ℝ => poolAvg M.n q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ => poolAvg M.n q.1 q.2) =
        fun q => (∑ j ∈ Finset.range M.n, q.1 ^ j * q.2 ^ (M.n - 1 - j)) / (M.n : ℝ) := by
      ext q; exact poolAvg_eq_sum M.n (by have := M.hn; omega) q.1 q.2
    rw [heq]; fun_prop
  have hGext_cont : ∀ G : C(UnitI, ℝ), Continuous (extendUnitI G) := fun G =>
    G.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)
  have hmin_lip : ∀ x y z : ℝ, |min x y - min x z| ≤ |y - z| := fun x y z => by
    rw [abs_le]
    rcases le_total x y with h1 | h1 <;> rcases le_total x z with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self (y - z), neg_le_abs (y - z)]
  -- Bound each of the `K + 1` integral terms uniformly in `v ∈ [0, 1]`
  intro ε hε
  set δ := ε / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hbase : ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1,
      |(∫ u in (min v (ps k).r)..v, (extendUnitI (Gs k) u) ^ (M.n - 1)) -
        (∫ u in (min v p₀.r)..v, (extendUnitI G₀ u) ^ (M.n - 1))| < δ := by
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ((KPoolParam.continuous_r.tendsto p₀).comp hp))
      (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := hpow_unif (M.n - 1) (δ / 3) (by linarith)
    refine ⟨max N₁ N₂, fun k hk v hv => ?_⟩
    have hc1 : Continuous (fun u => (extendUnitI (Gs k) u) ^ (M.n - 1)) := (hGext_cont (Gs k)).pow _
    have hc0 : Continuous (fun u => (extendUnitI G₀ u) ^ (M.n - 1)) := (hGext_cont G₀).pow _
    have hsplit : (∫ u in (min v (ps k).r)..v, (extendUnitI (Gs k) u) ^ (M.n - 1)) -
        (∫ u in (min v p₀.r)..v, (extendUnitI G₀ u) ^ (M.n - 1)) =
        (∫ u in (min v (ps k).r)..(min v p₀.r), (extendUnitI (Gs k) u) ^ (M.n - 1)) +
        (∫ u in (min v p₀.r)..v, ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1))) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume)
        (hc1.intervalIntegrable (min v (ps k).r) (min v p₀.r)) (hc1.intervalIntegrable (min v p₀.r) v)
      have hb := intervalIntegral.integral_sub (μ := volume) (hc1.intervalIntegrable (min v p₀.r) v)
        (hc0.intervalIntegrable (min v p₀.r) v)
      linarith
    rw [hsplit]
    have hB1 : |∫ u in (min v (ps k).r)..(min v p₀.r), (extendUnitI (Gs k) u) ^ (M.n - 1)| ≤
        |min v p₀.r - min v (ps k).r| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := min v (ps k).r) (b := min v p₀.r) (f := fun u => (extendUnitI (Gs k) u) ^ (M.n - 1))
        (fun u hu => by
          rw [Real.norm_eq_abs]
          have hu01 : u ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc
            ⟨le_min hv.1 (ps k).hr0, (min_le_left _ _).trans hv.2⟩
            ⟨le_min hv.1 p₀.hr0, (min_le_left _ _).trans hv.2⟩ (uIoc_subset_uIcc hu)
          have hm := extendUnitI_mem_Icc (hGs k) hu01
          have hx0 := (M.F_mem_Icc_Iic hu01.2).1.trans hm.1
          rw [abs_of_nonneg (pow_nonneg hx0 _)]; exact pow_le_one₀ hx0 hm.2)
      simpa only [Real.norm_eq_abs, one_mul] using h
    have hB2 : |∫ u in (min v p₀.r)..v, ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1))| ≤
        (δ / 3) * |v - min v p₀.r| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / 3)
        (a := min v p₀.r) (b := v) (f := fun u => (extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1))
        (fun u hu => by
          rw [Real.norm_eq_abs]
          have hu01 : u ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc
            ⟨le_min hv.1 p₀.hr0, (min_le_left _ _).trans hv.2⟩ hv (uIoc_subset_uIcc hu)
          exact hN₂ k (le_trans (le_max_right _ _) hk) u hu01)
    have hlen : |v - min v p₀.r| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      linarith [hv.2, le_min hv.1 p₀.hr0]
    have hkr : |(ps k).r - p₀.r| < δ / 2 := by
      simpa [Real.dist_eq] using hN₁ k (le_trans (le_max_left _ _) hk)
    have hm1 := hmin_lip v p₀.r (ps k).r
    rw [abs_sub_comm p₀.r (ps k).r] at hm1
    have htri := abs_add_le (∫ u in (min v (ps k).r)..(min v p₀.r), (extendUnitI (Gs k) u) ^ (M.n - 1))
      (∫ u in (min v p₀.r)..v, ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1)))
    nlinarith
  have hpool_term : ∀ i : Fin K, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1,
      |(∫ u in (min v ((ps k).α i))..(min v ((ps k).β i)),
          (poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
            (extendUnitI (Gs k) u) ^ (M.n - 1))) -
        (∫ u in (min v (p₀.α i))..(min v (p₀.β i)),
          (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)) -
            (extendUnitI G₀ u) ^ (M.n - 1)))| < δ := by
    intro i
    have hα_lim := ((KPoolParam.continuous_α i).tendsto p₀).comp hp
    have hβ_lim := ((KPoolParam.continuous_β i).tendsto p₀).comp hp
    have hx_lim : Tendsto (fun k => poolAvg M.n (extendUnitI (Gs k) ((ps k).α i))
        (extendUnitI (Gs k) ((ps k).β i))) atTop
        (𝓝 (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)))) :=
      (hpool_cont.tendsto _).comp ((heval_lim hα_lim).prodMk_nhds (heval_lim hβ_lim))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hα_lim) (δ / 8) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hβ_lim) (δ / 8) (by linarith)
    obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hx_lim) (δ / 5) (by linarith)
    obtain ⟨N₄, hN₄⟩ := hpow_unif (M.n - 1) (δ / 5) (by linarith)
    refine ⟨max N₁ (max N₂ (max N₃ N₄)), fun k hk v hv => ?_⟩
    set fk : ℝ → ℝ := fun u =>
      poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
        (extendUnitI (Gs k) u) ^ (M.n - 1)
    set f0 : ℝ → ℝ := fun u =>
      poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)) -
        (extendUnitI G₀ u) ^ (M.n - 1)
    have hfk_c : Continuous fk := continuous_const.sub ((hGext_cont (Gs k)).pow _)
    have hf0_c : Continuous f0 := continuous_const.sub ((hGext_cont G₀).pow _)
    have hfk_bd : ∀ u ∈ Icc (0 : ℝ) 1, |fk u| ≤ 2 := fun u hu => by
      have hm_u := extendUnitI_mem_Icc (hGs k) hu
      have hm_α := extendUnitI_mem_Icc (hGs k) ⟨(ps k).hα0 i, (ps k).hα1 i⟩
      have hm_β := extendUnitI_mem_Icc (hGs k) ⟨(ps k).hβ0 i, (ps k).hβ1 i⟩
      have hu0 := (M.F_mem_Icc_Iic hu.2).1.trans hm_u.1
      have hα0 := (M.F_mem_Icc_Iic ((ps k).hα1 i)).1.trans hm_α.1
      have hβ0 := (M.F_mem_Icc_Iic ((ps k).hβ1 i)).1.trans hm_β.1
      have hp_nn := poolAvg_nonneg M.hn hα0 hβ0
      have hp_le := poolAvg_le_one M.hn hα0 hm_α.2 hβ0 hm_β.2
      have hpow_nn : 0 ≤ (extendUnitI (Gs k) u) ^ (M.n - 1) := pow_nonneg hu0 _
      have hpow_le : (extendUnitI (Gs k) u) ^ (M.n - 1) ≤ 1 := pow_le_one₀ hu0 hm_u.2
      dsimp only [fk]; rw [abs_le]; constructor <;> linarith
    set ak := min v ((ps k).α i); set bk := min v ((ps k).β i)
    set a0 := min v (p₀.α i); set b0 := min v (p₀.β i)
    have hak : ak ∈ Icc (0 : ℝ) 1 := ⟨le_min hv.1 ((ps k).hα0 i), (min_le_left _ _).trans hv.2⟩
    have hbk : bk ∈ Icc (0 : ℝ) 1 := ⟨le_min hv.1 ((ps k).hβ0 i), (min_le_left _ _).trans hv.2⟩
    have ha0 : a0 ∈ Icc (0 : ℝ) 1 := ⟨le_min hv.1 (p₀.hα0 i), (min_le_left _ _).trans hv.2⟩
    have hb0 : b0 ∈ Icc (0 : ℝ) 1 := ⟨le_min hv.1 (p₀.hβ0 i), (min_le_left _ _).trans hv.2⟩
    have hsplit : (∫ u in ak..bk, fk u) - (∫ u in a0..b0, f0 u) =
        (∫ u in ak..a0, fk u) + (∫ u in b0..bk, fk u) + (∫ u in a0..b0, (fk u - f0 u)) := by
      have s1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hfk_c.intervalIntegrable ak a0) (hfk_c.intervalIntegrable a0 bk)
      have s2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hfk_c.intervalIntegrable a0 b0) (hfk_c.intervalIntegrable b0 bk)
      have s3 := intervalIntegral.integral_sub (μ := volume) (hfk_c.intervalIntegrable a0 b0) (hf0_c.intervalIntegrable a0 b0)
      linarith
    change |(∫ u in ak..bk, fk u) - (∫ u in a0..b0, f0 u)| < δ
    rw [hsplit]
    have hB1 : |∫ u in ak..a0, fk u| ≤ 2 * |a0 - ak| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 2)
        (a := ak) (b := a0) (f := fk) (fun u hu => by
          rw [Real.norm_eq_abs]; exact hfk_bd u (uIcc_subset_Icc hak ha0 (uIoc_subset_uIcc hu)))
    have hB2 : |∫ u in b0..bk, fk u| ≤ 2 * |bk - b0| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 2)
        (a := b0) (b := bk) (f := fk) (fun u hu => by
          rw [Real.norm_eq_abs]; exact hfk_bd u (uIcc_subset_Icc hb0 hbk (uIoc_subset_uIcc hu)))
    have hk3 : |poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
        poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i))| < δ / 5 := by
      simpa [Real.dist_eq] using hN₃ k (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk)
    have hB3 : |∫ u in a0..b0, (fk u - f0 u)| ≤ (2 * δ / 5) * |b0 - a0| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * δ / 5)
        (a := a0) (b := b0) (f := fun u => fk u - f0 u) (fun u hu => by
          rw [Real.norm_eq_abs]
          have hu01 := uIcc_subset_Icc ha0 hb0 (uIoc_subset_uIcc hu)
          have hk4 := hN₄ k (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk) u hu01
          have hrew : fk u - f0 u =
              (poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
                poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i))) -
              ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1)) := by
            dsimp only [fk, f0]; ring
          rw [hrew]; exact (abs_sub _ _).trans (by linarith))
    have hka : |(ps k).α i - p₀.α i| < δ / 8 := by
      simpa [Real.dist_eq] using hN₁ k (le_trans (le_max_left _ _) hk)
    have hkb : |(ps k).β i - p₀.β i| < δ / 8 := by
      simpa [Real.dist_eq] using hN₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have ha_d : |a0 - ak| ≤ |(ps k).α i - p₀.α i| := by
      rw [abs_sub_comm ((ps k).α i) (p₀.α i)]; exact hmin_lip v (p₀.α i) ((ps k).α i)
    have hb_d : |bk - b0| ≤ |(ps k).β i - p₀.β i| := hmin_lip v ((ps k).β i) (p₀.β i)
    have hlen : |b0 - a0| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha0.1, ha0.2, hb0.1, hb0.2]
    have htri1 := abs_add_le ((∫ u in ak..a0, fk u) + (∫ u in b0..bk, fk u)) (∫ u in a0..b0, (fk u - f0 u))
    have htri2 := abs_add_le (∫ u in ak..a0, fk u) (∫ u in b0..bk, fk u)
    nlinarith
  obtain ⟨N₀, hN₀⟩ := hbase
  choose Ni hNi using hpool_term
  refine ⟨max N₀ (Finset.univ.sup Ni), fun k hk v hv => ?_⟩
  unfold kPoolSurplusFormula
  have hrew : (∫ u in (min v (ps k).r)..v, (extendUnitI (Gs k) u) ^ (M.n - 1)) +
      (∑ i : Fin K, ∫ u in (min v ((ps k).α i))..(min v ((ps k).β i)),
        (poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
          (extendUnitI (Gs k) u) ^ (M.n - 1))) -
      ((∫ u in (min v p₀.r)..v, (extendUnitI G₀ u) ^ (M.n - 1)) +
        ∑ i : Fin K, ∫ u in (min v (p₀.α i))..(min v (p₀.β i)),
          (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)) -
            (extendUnitI G₀ u) ^ (M.n - 1))) =
      ((∫ u in (min v (ps k).r)..v, (extendUnitI (Gs k) u) ^ (M.n - 1)) -
        (∫ u in (min v p₀.r)..v, (extendUnitI G₀ u) ^ (M.n - 1))) +
      ∑ i : Fin K,
        ((∫ u in (min v ((ps k).α i))..(min v ((ps k).β i)),
            (poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
              (extendUnitI (Gs k) u) ^ (M.n - 1))) -
          (∫ u in (min v (p₀.α i))..(min v (p₀.β i)),
            (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)) -
              (extendUnitI G₀ u) ^ (M.n - 1)))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have hsum_bd : |∑ i : Fin K,
      ((∫ u in (min v ((ps k).α i))..(min v ((ps k).β i)),
          (poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
            (extendUnitI (Gs k) u) ^ (M.n - 1))) -
        (∫ u in (min v (p₀.α i))..(min v (p₀.β i)),
          (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)) -
            (extendUnitI G₀ u) ^ (M.n - 1))))| ≤ (K : ℝ) * δ := by
    calc _ ≤ ∑ i : Fin K, |(∫ u in (min v ((ps k).α i))..(min v ((ps k).β i)),
            (poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
              (extendUnitI (Gs k) u) ^ (M.n - 1))) -
          (∫ u in (min v (p₀.α i))..(min v (p₀.β i)),
            (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)) -
              (extendUnitI G₀ u) ^ (M.n - 1)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin K, δ := Finset.sum_le_sum fun i _ =>
          (hNi i k (le_trans (le_trans (Finset.le_sup (f := Ni) (Finset.mem_univ i)) (le_max_right _ _)) hk) v hv).le
      _ = (K : ℝ) * δ := by simp
  have hbase_k := hN₀ k (le_trans (le_max_left _ _) hk) v hv
  have htri := abs_add_le
    ((∫ u in (min v (ps k).r)..v, (extendUnitI (Gs k) u) ^ (M.n - 1)) -
      (∫ u in (min v p₀.r)..v, (extendUnitI G₀ u) ^ (M.n - 1)))
    (∑ i : Fin K,
      ((∫ u in (min v ((ps k).α i))..(min v ((ps k).β i)),
          (poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
            (extendUnitI (Gs k) u) ^ (M.n - 1))) -
        (∫ u in (min v (p₀.α i))..(min v (p₀.β i)),
          (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)) -
            (extendUnitI G₀ u) ^ (M.n - 1)))))
  have hKδ : ((K : ℝ) + 1) * δ = ε / 2 := by
    dsimp only [δ]; field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]
  linarith

/-- Convergence of `kPoolAllocEffFormula` and `kPoolRevFormula` along `(ps k, Gs k) → (p₀, G₀)`. -/
private lemma tendsto_kPoolAllocEff_and_rev (M : Market) (K : ℕ)
    {ps : ℕ → KPoolParam K} {p₀ : KPoolParam K}
    {Gs : ℕ → C(UnitI, ℝ)} {G₀ : C(UnitI, ℝ)}
    (hp : Tendsto ps atTop (𝓝 p₀))
    (hGs : ∀ k, Gs k ∈ EffDistSet M) (hG₀ : G₀ ∈ EffDistSet M)
    (hG : Tendsto Gs atTop (𝓝 G₀)) :
    Tendsto (fun k => kPoolAllocEffFormula M K (ps k) (extendUnitI (Gs k))) atTop
      (𝓝 (kPoolAllocEffFormula M K p₀ (extendUnitI G₀))) ∧
    Tendsto (fun k => kPoolRevFormula M K (ps k) (extendUnitI (Gs k))) atTop
      (𝓝 (kPoolRevFormula M K p₀ (extendUnitI G₀))) := by
  have hGext_cont : ∀ G : C(UnitI, ℝ), Continuous (extendUnitI G) := fun G =>
    G.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)
  have hG_bd : ∀ (G : C(UnitI, ℝ)), G ∈ EffDistSet M → ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ extendUnitI G u ∧ extendUnitI G u ≤ 1 := fun G hG' u hu => by
    have hm := extendUnitI_mem_Icc hG' hu
    exact ⟨(M.F_mem_Icc_Iic hu.2).1.trans hm.1, hm.2⟩
  have hpow_lip : ∀ (m : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |x ^ m - y ^ m| ≤ (m : ℝ) * |x - y| := by
    intro m x y hx0' hx1' hy0' hy1'
    induction m with
    | zero => simp
    | succ d ih =>
      have hid : x ^ (d + 1) - y ^ (d + 1) = (x - y) * x ^ d + y * (x ^ d - y ^ d) := by ring
      rw [hid]
      have hxd : |x ^ d| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hx0' d)]; exact pow_le_one₀ hx0' hx1'
      have hyabs : |y| ≤ 1 := by rwa [abs_of_nonneg hy0']
      calc |(x - y) * x ^ d + y * (x ^ d - y ^ d)|
          ≤ |(x - y) * x ^ d| + |y * (x ^ d - y ^ d)| := abs_add_le _ _
        _ = |x - y| * |x ^ d| + |y| * |x ^ d - y ^ d| := by rw [abs_mul, abs_mul]
        _ ≤ |x - y| * 1 + 1 * ((d : ℝ) * |x - y|) :=
            add_le_add (mul_le_mul_of_nonneg_left hxd (abs_nonneg _))
              (mul_le_mul hyabs ih (abs_nonneg _) zero_le_one)
        _ = ((d + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring
  have hpow_unif : ∀ m : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ Icc (0 : ℝ) 1,
      |(extendUnitI (Gs k) u) ^ m - (extendUnitI G₀ u) ^ m| ≤ ε := by
    intro m ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hG) (ε / ((m : ℝ) + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun k hk u hu => ?_⟩
    have hm1 := hG_bd (Gs k) (hGs k) u hu
    have hm0 := hG_bd G₀ hG₀ u hu
    have hdist : |extendUnitI (Gs k) u - extendUnitI G₀ u| ≤ dist (Gs k) G₀ :=
      extendUnitI_dist_le (Gs k) G₀ u
    calc |(extendUnitI (Gs k) u) ^ m - (extendUnitI G₀ u) ^ m|
        ≤ (m : ℝ) * |extendUnitI (Gs k) u - extendUnitI G₀ u| := hpow_lip m hm1.1 hm1.2 hm0.1 hm0.2
      _ ≤ ((m : ℝ) + 1) * dist (Gs k) G₀ := mul_le_mul (by linarith) hdist (abs_nonneg _) (by positivity)
      _ ≤ ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hN k hk).le (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have heval_lim : ∀ {vs : ℕ → ℝ} {v₀ : ℝ}, Tendsto vs atTop (𝓝 v₀) →
      Tendsto (fun k => extendUnitI (Gs k) (vs k)) atTop (𝓝 (extendUnitI G₀ v₀)) := by
    intro vs v₀ hv
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (((hGext_cont G₀).tendsto v₀).comp hv)) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have h1 : dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) ≤ dist (Gs k) G₀ := by
      rw [Real.dist_eq]; exact extendUnitI_dist_le (Gs k) G₀ (vs k)
    calc dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ v₀)
        ≤ dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) +
          dist (extendUnitI G₀ (vs k)) (extendUnitI G₀ v₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 (hN₁ k (le_trans (le_max_left _ _) hk)))
          (hN₂ k (le_trans (le_max_right _ _) hk))
      _ = ε := add_halves ε
  have hpool_cont : Continuous (fun q : ℝ × ℝ => poolAvg M.n q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ => poolAvg M.n q.1 q.2) =
        fun q => (∑ j ∈ Finset.range M.n, q.1 ^ j * q.2 ^ (M.n - 1 - j)) / (M.n : ℝ) := by
      ext q; exact poolAvg_eq_sum M.n (by have := M.hn; omega) q.1 q.2
    rw [heq]; fun_prop
  have hr_lim := (KPoolParam.continuous_r.tendsto p₀).comp hp
  have hα_lim : ∀ i, Tendsto (fun k => (ps k).α i) atTop (𝓝 (p₀.α i)) := fun i =>
    ((KPoolParam.continuous_α i).tendsto p₀).comp hp
  have hβ_lim : ∀ i, Tendsto (fun k => (ps k).β i) atTop (𝓝 (p₀.β i)) := fun i =>
    ((KPoolParam.continuous_β i).tendsto p₀).comp hp
  have hxbar_lim : ∀ i, Tendsto (fun k => poolAvg M.n (extendUnitI (Gs k) ((ps k).α i))
      (extendUnitI (Gs k) ((ps k).β i))) atTop
      (𝓝 (poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i)))) := fun i =>
    (hpool_cont.tendsto _).comp ((heval_lim (hα_lim i)).prodMk_nhds (heval_lim (hβ_lim i)))
  -- 1. Convergence of `kPoolAllocEffFormula`
  have halloc_eff : Tendsto (fun k => kPoolAllocEffFormula M K (ps k) (extendUnitI (Gs k))) atTop
      (𝓝 (kPoolAllocEffFormula M K p₀ (extendUnitI G₀))) := by
    unfold kPoolAllocEffFormula
    apply Tendsto.add
    · exact tendsto_intervalIntegral_unif
        (tendsto_const_nhds.max hr_lim) tendsto_const_nhds
        (fun k => ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le (ps k).hr1⟩)
        (fun _ => ⟨zero_le_one, le_rfl⟩)
        ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le p₀.hr1⟩ ⟨zero_le_one, le_rfl⟩
        (fun k => ((hGext_cont (Gs k)).pow _).continuousOn)
        (((hGext_cont G₀).pow _).continuousOn)
        zero_lt_one
        (fun k u hu => by
          have hb := hG_bd (Gs k) (hGs k) u hu
          rw [abs_of_nonneg (pow_nonneg hb.1 _)]; exact pow_le_one₀ hb.1 hb.2)
        (hpow_unif M.n)
    · refine tendsto_finset_sum' Finset.univ fun i _ => ?_
      refine tendsto_intervalIntegral_unif (C := 2)
        (tendsto_const_nhds.max (hα_lim i)) (tendsto_const_nhds.max (hβ_lim i))
        (fun k => ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le ((ps k).hα1 i)⟩)
        (fun k => ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le ((ps k).hβ1 i)⟩)
        ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le (p₀.hα1 i)⟩
        ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le (p₀.hβ1 i)⟩
        (fun k => ((continuous_const.sub ((hGext_cont (Gs k)).pow _)).mul (hGext_cont (Gs k))).continuousOn)
        (((continuous_const.sub ((hGext_cont G₀).pow _)).mul (hGext_cont G₀)).continuousOn)
        two_pos
        (fun k u hu => by
          have hbu := hG_bd (Gs k) (hGs k) u hu
          have hbα := hG_bd (Gs k) (hGs k) ((ps k).α i) ⟨(ps k).hα0 i, (ps k).hα1 i⟩
          have hbβ := hG_bd (Gs k) (hGs k) ((ps k).β i) ⟨(ps k).hβ0 i, (ps k).hβ1 i⟩
          have hp_nn := poolAvg_nonneg M.hn hbα.1 hbβ.1
          have hp_le := poolAvg_le_one M.hn hbα.1 hbα.2 hbβ.1 hbβ.2
          have hpn_nn : 0 ≤ (extendUnitI (Gs k) u) ^ (M.n - 1) := pow_nonneg hbu.1 _
          have hpn_le : (extendUnitI (Gs k) u) ^ (M.n - 1) ≤ 1 := pow_le_one₀ hbu.1 hbu.2
          rw [abs_mul, abs_of_nonneg hbu.1]
          have hsub : |poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i)) -
              (extendUnitI (Gs k) u) ^ (M.n - 1)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
          nlinarith)
        (fun ε hε => by
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hxbar_lim i)) (ε / 3) (by linarith)
          obtain ⟨N₂, hN₂⟩ := hpow_unif (M.n - 1) (ε / 3) (by linarith)
          obtain ⟨N₃, hN₃⟩ := hpow_unif 1 (ε / 6) (by linarith)
          refine ⟨max N₁ (max N₂ N₃), fun k hk u hu => ?_⟩
          set Xk := poolAvg M.n (extendUnitI (Gs k) ((ps k).α i)) (extendUnitI (Gs k) ((ps k).β i))
          set X0 := poolAvg M.n (extendUnitI G₀ (p₀.α i)) (extendUnitI G₀ (p₀.β i))
          have hbu := hG_bd (Gs k) (hGs k) u hu
          have hbu0 := hG_bd G₀ hG₀ u hu
          have hbα0 := hG_bd G₀ hG₀ (p₀.α i) ⟨p₀.hα0 i, p₀.hα1 i⟩
          have hbβ0 := hG_bd G₀ hG₀ (p₀.β i) ⟨p₀.hβ0 i, p₀.hβ1 i⟩
          have hX0_nn := poolAvg_nonneg M.hn hbα0.1 hbβ0.1
          have hX0_le := poolAvg_le_one M.hn hbα0.1 hbα0.2 hbβ0.1 hbβ0.2
          have hrew : (Xk - (extendUnitI (Gs k) u) ^ (M.n - 1)) * extendUnitI (Gs k) u -
              (X0 - (extendUnitI G₀ u) ^ (M.n - 1)) * extendUnitI G₀ u =
              ((Xk - X0) - ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1))) *
                extendUnitI (Gs k) u +
              (X0 - (extendUnitI G₀ u) ^ (M.n - 1)) * (extendUnitI (Gs k) u - extendUnitI G₀ u) := by ring
          rw [hrew]
          have h1 : |Xk - X0| < ε / 3 := by simpa [Real.dist_eq] using hN₁ k (le_trans (le_max_left _ _) hk)
          have h2 := hN₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk) u hu
          have h3 : |extendUnitI (Gs k) u - extendUnitI G₀ u| ≤ ε / 6 := by
            simpa only [pow_one] using hN₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk) u hu
          have hsub_bd : |X0 - (extendUnitI G₀ u) ^ (M.n - 1)| ≤ 2 := by
            have hpn_nn : 0 ≤ (extendUnitI G₀ u) ^ (M.n - 1) := pow_nonneg hbu0.1 _
            have hpn_le : (extendUnitI G₀ u) ^ (M.n - 1) ≤ 1 := pow_le_one₀ hbu0.1 hbu0.2
            rw [abs_le]; constructor <;> linarith
          calc _ ≤ |((Xk - X0) - ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1))) *
                  extendUnitI (Gs k) u| +
                |(X0 - (extendUnitI G₀ u) ^ (M.n - 1)) * (extendUnitI (Gs k) u - extendUnitI G₀ u)| := abs_add_le _ _
            _ = |(Xk - X0) - ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1))| *
                  extendUnitI (Gs k) u +
                |X0 - (extendUnitI G₀ u) ^ (M.n - 1)| * |extendUnitI (Gs k) u - extendUnitI G₀ u| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hbu.1]
            _ ≤ (|Xk - X0| + |(extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1)|) * 1 +
                  2 * (ε / 6) := by
                have hpart1 : |(Xk - X0) - ((extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1))| *
                    extendUnitI (Gs k) u ≤
                    (|Xk - X0| + |(extendUnitI (Gs k) u) ^ (M.n - 1) - (extendUnitI G₀ u) ^ (M.n - 1)|) * 1 :=
                  mul_le_mul (abs_sub _ _) hbu.2 hbu.1 (add_nonneg (abs_nonneg _) (abs_nonneg _))
                have hpart2 : |X0 - (extendUnitI G₀ u) ^ (M.n - 1)| * |extendUnitI (Gs k) u - extendUnitI G₀ u| ≤
                    2 * (ε / 6) :=
                  mul_le_mul hsub_bd h3 (abs_nonneg _) (by norm_num)
                linarith
            _ ≤ ε := by linarith)
  refine ⟨halloc_eff, ?_⟩
  -- 2. Convergence of `kPoolRevFormula`
  have hsurp_pt : ∀ v ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k => kPoolSurplusFormula M K (ps k) (extendUnitI (Gs k)) v) atTop
        (𝓝 (kPoolSurplusFormula M K p₀ (extendUnitI G₀) v)) := by
    intro v hv
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := tendsto_kPoolSurplusFormula_unif M K hp hGs hG₀ hG ε hε
    exact ⟨N, fun k hk => by rw [Real.dist_eq]; exact hN k hk v hv⟩
  have hint_top : Tendsto (fun k => ∫ v in (ps k).r..1, (extendUnitI (Gs k) v) ^ M.n) atTop
      (𝓝 (∫ v in p₀.r..1, (extendUnitI G₀ v) ^ M.n)) :=
    tendsto_intervalIntegral_unif hr_lim tendsto_const_nhds
      (fun k => ⟨(ps k).hr0, (ps k).hr1⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)
      ⟨p₀.hr0, p₀.hr1⟩ ⟨zero_le_one, le_rfl⟩
      (fun k => ((hGext_cont (Gs k)).pow _).continuousOn)
      (((hGext_cont G₀).pow _).continuousOn) zero_lt_one
      (fun k u hu => by have hb := hG_bd (Gs k) (hGs k) u hu; rw [abs_of_nonneg (pow_nonneg hb.1 _)]; exact pow_le_one₀ hb.1 hb.2)
      (hpow_unif M.n)
  unfold kPoolRevFormula
  refine (((tendsto_const_nhds.sub (hr_lim.mul ((heval_lim hr_lim).pow M.n))).sub hint_top).add ?_).sub
    (tendsto_const_nhds.mul
      (((hsurp_pt 1 ⟨zero_le_one, le_rfl⟩).sub
        ((hsurp_pt M.a ⟨M.ha0, M.ha1.le⟩).mul (heval_lim tendsto_const_nhds))).sub halloc_eff))
  refine tendsto_finset_sum' Finset.univ fun i _ => ?_
  have hint_G1 : Tendsto (fun k => ∫ v in ((ps k).α i)..((ps k).β i), extendUnitI (Gs k) v) atTop
      (𝓝 (∫ v in (p₀.α i)..(p₀.β i), extendUnitI G₀ v)) :=
    tendsto_intervalIntegral_unif (hα_lim i) (hβ_lim i)
      (fun k => ⟨(ps k).hα0 i, (ps k).hα1 i⟩) (fun k => ⟨(ps k).hβ0 i, (ps k).hβ1 i⟩)
      ⟨p₀.hα0 i, p₀.hα1 i⟩ ⟨p₀.hβ0 i, p₀.hβ1 i⟩
      (fun k => (hGext_cont (Gs k)).continuousOn) (hGext_cont G₀).continuousOn zero_lt_one
      (fun k u hu => by have hb := hG_bd (Gs k) (hGs k) u hu; rw [abs_of_nonneg hb.1]; exact hb.2)
      (fun ε hε => by simpa only [pow_one] using hpow_unif 1 ε hε)
  have hint_Gn : Tendsto (fun k => ∫ v in ((ps k).α i)..((ps k).β i), (extendUnitI (Gs k) v) ^ M.n) atTop
      (𝓝 (∫ v in (p₀.α i)..(p₀.β i), (extendUnitI G₀ v) ^ M.n)) :=
    tendsto_intervalIntegral_unif (hα_lim i) (hβ_lim i)
      (fun k => ⟨(ps k).hα0 i, (ps k).hα1 i⟩) (fun k => ⟨(ps k).hβ0 i, (ps k).hβ1 i⟩)
      ⟨p₀.hα0 i, p₀.hα1 i⟩ ⟨p₀.hβ0 i, p₀.hβ1 i⟩
      (fun k => ((hGext_cont (Gs k)).pow _).continuousOn) (((hGext_cont G₀).pow _).continuousOn) zero_lt_one
      (fun k u hu => by have hb := hG_bd (Gs k) (hGs k) u hu; rw [abs_of_nonneg (pow_nonneg hb.1 _)]; exact pow_le_one₀ hb.1 hb.2)
      (hpow_unif M.n)
  exact ((tendsto_const_nhds.mul (hxbar_lim i)).mul
    ((((hβ_lim i).mul (heval_lim (hβ_lim i))).sub ((hα_lim i).mul (heval_lim (hα_lim i)))).sub hint_G1)).sub
    ((((hβ_lim i).mul ((heval_lim (hβ_lim i)).pow M.n)).sub
      ((hα_lim i).mul ((heval_lim (hα_lim i)).pow M.n))).sub hint_Gn)

/-- Extract a `VisitStrategy M` from any feasible vector of effective distributions
`G : Fin M.m → C(UnitI, ℝ)` in `EffDistSet M` satisfying `∑ j, (1 - G j v) = 1 - M.F v`. -/
private lemma exists_visitStrategy_of_effDistC (M : Market) (G : Fin M.m → C(UnitI, ℝ))
    (hG_mem : ∀ j, G j ∈ EffDistSet M)
    (hG_sum : ∀ v : UnitI, ∑ j : Fin M.m, (1 - G j v) = 1 - M.F v.1) :
    ∃ θ : VisitStrategy M, ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      effDist M θ j v = extendUnitI (G j) v := by
  obtain ⟨B, hBpos, hB⟩ := M.f_bddAbove
  let fExt : ℝ → ℝ := fun v => M.f (max M.a (min 1 v))
  have hfExt_cont : Continuous fExt :=
    M.hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun v => ⟨le_max_left _ _, max_le M.ha1.le (min_le_left _ _)⟩)
  have hfExt_eq : ∀ {v : ℝ}, v ∈ Icc M.a 1 → fExt v = M.f v := fun hv => by
    unfold fExt; rw [min_eq_right hv.2, max_eq_right hv.1]
  let g : Fin M.m → ℝ → ℝ := fun j v => extendUnitI (G j) v
  have hg_diff : ∀ j, ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      0 ≤ g j v - g j u ∧ g j v - g j u ≤ M.F v - M.F u := fun j u v hu0 huv hv1 => by
    dsimp only [g]
    rw [extendUnitI_eq ⟨hu0, huv.trans hv1⟩, extendUnitI_eq ⟨hu0.trans huv, hv1⟩]
    exact (hG_mem j).2 ⟨u, ⟨hu0, huv.trans hv1⟩⟩ ⟨v, ⟨hu0.trans huv, hv1⟩⟩ huv
  have hg_lip : ∀ j, LipschitzOnWith (Real.toNNReal B) (g j) (Icc M.a 1) := by
    intro j
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B hBpos.le]
    have hF_lip : ∀ {u v : ℝ}, M.a ≤ u → u ≤ v → v ≤ 1 → M.F v - M.F u ≤ B * (v - u) := by
      intro u v hau huv hv1
      rw [← M.integral_f (huv.trans hv1) hv1]
      calc ∫ t in u..v, M.f t
          ≤ ∫ _t in u..v, B := intervalIntegral.integral_mono_on huv
            (M.f_intervalIntegrable (huv.trans hv1) hv1) intervalIntegrable_const
            (fun t ht => hB t (ht.2.trans hv1))
        _ = B * (v - u) := by simp [mul_comm]
    rcases le_total x y with hle | hle
    · have hd := hg_diff j (M.ha0.trans hx.1) hle hy.2
      rw [abs_of_nonpos (by linarith [hd.1]), abs_of_nonpos (by linarith)]
      linarith [hd.2, hF_lip hx.1 hle hy.2]
    · have hd := hg_diff j (M.ha0.trans hy.1) hle hx.2
      rw [abs_of_nonneg hd.1, abs_of_nonneg (by linarith)]
      linarith [hd.2, hF_lip hy.1 hle hx.2]
  have hg_ac : ∀ j, AbsolutelyContinuousOnInterval (g j) M.a 1 := fun j =>
    ((hg_lip j).mono (by rw [uIcc_of_le M.ha1.le])).absolutelyContinuousOnInterval
  have hg_ae_diff : ∀ j, ∀ᵐ v ∂volume, v ∈ uIcc M.a 1 → DifferentiableAt ℝ (g j) v :=
    fun j => (hg_ac j).ae_differentiableAt
  let GoodSet : Set ℝ :=
    {v ∈ Ioo M.a 1 | (∀ j : Fin M.m, 0 ≤ deriv (g j) v) ∧ ∑ j : Fin M.m, deriv (g j) v = fExt v}
  have hGood_meas : MeasurableSet GoodSet := by
    have h1 : MeasurableSet (Ioo M.a 1) := measurableSet_Ioo
    have h2 : MeasurableSet {v : ℝ | ∀ j : Fin M.m, 0 ≤ deriv (g j) v} := by
      have : {v : ℝ | ∀ j : Fin M.m, 0 ≤ deriv (g j) v} = ⋂ j : Fin M.m, {v | 0 ≤ deriv (g j) v} := by
        ext v; simp
      rw [this]; exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_deriv _)
    have h3 : MeasurableSet {v : ℝ | ∑ j : Fin M.m, deriv (g j) v = fExt v} :=
      measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun j _ => measurable_deriv _) hfExt_cont.measurable
    exact h1.inter (h2.inter h3)
  have hGood_ae : ∀ᵐ v ∂volume, v ∈ Ioo M.a 1 → v ∈ GoodSet := by
    have hall : ∀ᵐ v ∂volume, ∀ j : Fin M.m, v ∈ uIcc M.a 1 → DifferentiableAt ℝ (g j) v :=
      ae_all_iff.mpr hg_ae_diff
    filter_upwards [hall] with v hv hv_oo
    have hv_uIcc : v ∈ uIcc M.a 1 := by rw [uIcc_of_le M.ha1.le]; exact Ioo_subset_Icc_self hv_oo
    have hdiff_j : ∀ j, HasDerivAt (g j) (deriv (g j) v) v := fun j => (hv j hv_uIcc).hasDerivAt
    have hnn_j : ∀ j, 0 ≤ deriv (g j) v := by
      intro j
      have hright := (hasDerivAt_iff_tendsto_slope.mp (hdiff_j j)).mono_left (nhdsGT_le_nhdsNE v)
      have hev : ∀ᶠ y in 𝓝[>] v, 0 ≤ slope (g j) v y := by
        filter_upwards [Ioo_mem_nhdsGT hv_oo.2] with y hy
        rw [slope_def_field]
        exact div_nonneg (hg_diff j (M.ha0.trans hv_oo.1.le) hy.1.le hy.2.le).1 (sub_pos.mpr hy.1).le
      exact ge_of_tendsto hright hev
    have hsum_deriv : ∑ j : Fin M.m, deriv (g j) v = fExt v := by
      rw [hfExt_eq (Ioo_subset_Icc_self hv_oo)]
      have hsum_hd : HasDerivAt (fun x => ∑ j : Fin M.m, g j x) (∑ j : Fin M.m, deriv (g j) v) v :=
        HasDerivAt.fun_sum fun j _ => hdiff_j j
      have hF_hd : HasDerivAt (fun x => (M.m : ℝ) - 1 + M.F x) (M.f v) v :=
        (M.hF_deriv_open v hv_oo).const_add ((M.m : ℝ) - 1)
      have hev : (fun x => ∑ j : Fin M.m, g j x) =ᶠ[𝓝 v] (fun x => (M.m : ℝ) - 1 + M.F x) := by
        filter_upwards [isOpen_Ioo.mem_nhds hv_oo] with x hx
        have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hx.1.le, hx.2.le⟩
        have hs := hG_sum ⟨x, hx01⟩
        simp only [g, extendUnitI_eq hx01]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hs
        linarith
      exact (hsum_hd.congr_of_eventuallyEq hev.symm).unique hF_hd
    exact ⟨hv_oo, hnn_j, hsum_deriv⟩
  let θstar : VisitStrategy M :=
    { θ := fun j v => if v ∈ GoodSet then deriv (g j) v / fExt v else 1 / (M.m : ℝ)
      hmeas := fun j =>
        Measurable.ite hGood_meas ((measurable_deriv _).div hfExt_cont.measurable) measurable_const
      hnonneg := fun j v => by
        split_ifs with hv
        · exact div_nonneg (hv.2.1 j)
            (by rw [hfExt_eq (Ioo_subset_Icc_self hv.1)]; exact (M.hf_pos v (Ioo_subset_Icc_self hv.1)).le)
        · exact div_nonneg zero_le_one M.m_pos_real.le
      hsum := fun v _ => by
        split_ifs with hv
        · rw [← Finset.sum_div, hv.2.2]
          have hfpos : 0 < fExt v := by
            rw [hfExt_eq (Ioo_subset_Icc_self hv.1)]; exact M.hf_pos v (Ioo_subset_Icc_self hv.1)
          exact div_self hfpos.ne'
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_one_div_cancel M.m_pos_real.ne' }
  refine ⟨θstar, fun j v hv => ?_⟩
  have hIcc : ∀ u ∈ Icc M.a 1, effDist M θstar j u = g j u := by
    intro u hu
    unfold effDist
    have hcongr : ∫ t in u..1, θstar.θ j t * M.f t = ∫ t in u..1, deriv (g j) t := by
      apply intervalIntegral.integral_congr_ae
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
      filter_upwards [hGood_ae, hne1] with t ht ht1 hmem
      rw [uIoc_of_le hu.2] at hmem
      have ht_oo : t ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt hu.1 hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
      have ht_good : t ∈ GoodSet := ht ht_oo
      have hfpos : 0 < M.f t := M.hf_pos t (Ioo_subset_Icc_self ht_oo)
      simp only [θstar, ht_good, ↓reduceIte, hfExt_eq (Ioo_subset_Icc_self ht_oo)]
      exact div_mul_cancel₀ _ hfpos.ne'
    rw [hcongr]
    have hsub : uIcc u 1 ⊆ uIcc M.a 1 := by
      rw [uIcc_of_le hu.2, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc_left hu.1
    have hg1 : g j 1 = 1 := by
      dsimp only [g]; rw [extendUnitI_eq ⟨zero_le_one, le_rfl⟩]; exact (hG_mem j).1
    rw [((hg_ac j).mono hsub).integral_deriv_eq_sub, hg1]; ring
  by_cases hva : v ≤ M.a
  · have hg_const : g j v = g j M.a := by
      have hd := hg_diff j hv.1 hva M.ha1.le
      rw [M.hF_a, M.hF_below v hva, sub_self] at hd; linarith
    change effDist M θstar j v = g j v
    rw [effDist_const_below_a θstar j hva, hg_const]
    exact hIcc M.a (left_mem_Icc.mpr M.ha1.le)
  · exact hIcc v ⟨le_of_not_ge hva, hv.2⟩

/-- Set of sequentially rational payoff vectors `R_0(μ)` at mechanism profile `μ : Fin M.m → KPoolParam K`. -/
def srPayoffSet (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) : Set (Fin M.m → ℝ) :=
  {u | ∃ θ : VisitStrategy M,
    IsSR M (fun j => kPoolMech (μ j)) θ ∧ ∀ j : Fin M.m, u j = sellerRev M (kPoolMech (μ j)) θ j}

/-- Convex hull `R(μ) = co(R_0(μ))` of SR continuation payoffs at `μ`. -/
def srPayoffConv (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) : Set (Fin M.m → ℝ) :=
  convexHull ℝ (srPayoffSet M K μ)

/-- Compact payoff box `[0, 1]^m`. -/
def payoffBox (M : Market) : Set (Fin M.m → ℝ) :=
  Set.univ.pi (fun _ : Fin M.m => Icc (0 : ℝ) 1)

lemma isCompact_payoffBox (M : Market) : IsCompact (payoffBox M) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma convex_payoffBox (M : Market) : Convex ℝ (payoffBox M) :=
  convex_pi fun _ _ => convex_Icc (0 : ℝ) 1

lemma srPayoffSet_subset_payoffBox (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    srPayoffSet M K μ ⊆ payoffBox M := by
  rintro u ⟨θ, _, hu⟩ j _
  rw [hu j]; exact sellerRev_mem_Icc M (kPoolMech (μ j)) θ j

lemma srPayoffConv_subset_payoffBox (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    srPayoffConv M K μ ⊆ payoffBox M :=
  convexHull_min (srPayoffSet_subset_payoffBox M K μ) (convex_payoffBox M)

lemma srPayoffSet_nonempty (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    (srPayoffSet M K μ).Nonempty := by
  obtain ⟨θ, hSR⟩ := prop2_sr_exists M (fun j => kPoolMech (μ j))
  exact ⟨fun j => sellerRev M (kPoolMech (μ j)) θ j, θ, hSR, fun _ => rfl⟩

lemma srPayoffConv_nonempty (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    (srPayoffConv M K μ).Nonempty :=
  (srPayoffSet_nonempty M K μ).mono (subset_convexHull ℝ _)

lemma srPayoffConv_convex (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    Convex ℝ (srPayoffConv M K μ) :=
  convex_convexHull ℝ _

/-- Permutation equivariance of `srPayoffSet`: `u ∈ R_0(μ) ↔ u ∘ π ∈ R_0(μ ∘ π)`. -/
lemma srPayoffSet_equivariant (M : Market) (K : ℕ)
    (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K) (u : Fin M.m → ℝ) :
    u ∈ srPayoffSet M K μ ↔ (u ∘ π) ∈ srPayoffSet M K (μ ∘ π) := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin M.m)) (ν : Fin M.m → KPoolParam K) (v : Fin M.m → ℝ),
      v ∈ srPayoffSet M K ν → (v ∘ τ) ∈ srPayoffSet M K (ν ∘ τ) := by
    intro τ ν v ⟨θ, hSR, hv⟩
    let θ' : VisitStrategy M :=
      { θ := fun j t => θ.θ (τ j) t
        hmeas := fun j => θ.hmeas (τ j)
        hnonneg := fun j t => θ.hnonneg (τ j) t
        hsum := fun t ht => by
          rw [Equiv.sum_comp τ (fun j => θ.θ j t)]; exact θ.hsum t ht }
    have heff : ∀ j, effDist M θ' j = effDist M θ (τ j) := fun j => rfl
    refine ⟨θ', ?_, fun j => ?_⟩
    · filter_upwards [hSR] with t ht j k hjpos
      rw [heff j, heff k]
      exact ht (τ j) (τ k) hjpos
    · rw [Function.comp_apply, hv (τ j)]
      unfold sellerRev; rw [heff j]; rfl
  refine ⟨hfwd π μ u, fun h => ?_⟩
  have hback := hfwd π.symm (μ ∘ π) (u ∘ π) h
  have h1 : (μ ∘ π) ∘ π.symm = μ := by ext j : 1; simp
  have h2 : (u ∘ π) ∘ π.symm = u := by ext j : 1; simp
  rwa [h1, h2] at hback

/-- Permutation equivariance of `srPayoffConv`: `u ∈ R(μ) ↔ u ∘ π ∈ R(μ ∘ π)`. -/
lemma srPayoffConv_equivariant (M : Market) (K : ℕ)
    (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K) (u : Fin M.m → ℝ) :
    u ∈ srPayoffConv M K μ ↔ (u ∘ π) ∈ srPayoffConv M K (μ ∘ π) := by
  let L : (Fin M.m → ℝ) →ₗ[ℝ] (Fin M.m → ℝ) :=
    { toFun := fun v => v ∘ π
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have himg : L '' srPayoffSet M K μ = srPayoffSet M K (μ ∘ π) := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩; exact (srPayoffSet_equivariant M K π μ v).mp hv
    · intro hw
      refine ⟨w ∘ π.symm, (srPayoffSet_equivariant M K π μ (w ∘ π.symm)).mpr ?_, ?_⟩
      · have : (w ∘ π.symm) ∘ π = w := by ext j : 1; simp
        rwa [this]
      · ext j : 1; simp [L]
  have hch : L '' srPayoffConv M K μ = srPayoffConv M K (μ ∘ π) := by
    unfold srPayoffConv
    rw [LinearMap.image_convexHull, himg]
  constructor
  · intro hu; rw [← hch]; exact ⟨u, hu, rfl⟩
  · intro hcomp
    rw [← hch] at hcomp
    obtain ⟨v, hv, heq⟩ := hcomp
    have hv_eq : v = u := by
      ext j
      have := congrFun heq (π.symm j)
      simpa [L] using this
    rwa [← hv_eq]

private lemma kPoolSurplusFormula_congr_on_Icc (M : Market) {K : ℕ} (p : KPoolParam K)
    {G₁ G₂ : ℝ → ℝ} (hG : ∀ u ∈ Icc (0 : ℝ) 1, G₁ u = G₂ u) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    kPoolSurplusFormula M K p G₁ v = kPoolSurplusFormula M K p G₂ v := by
  unfold kPoolSurplusFormula
  congr 1
  · apply intervalIntegral.integral_congr; intro u hu; dsimp only
    rw [hG u (uIcc_subset_Icc ⟨le_min hv.1 p.hr0, (min_le_left _ _).trans hv.2⟩ hv hu)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply intervalIntegral.integral_congr; intro u hu; dsimp only
    have hu01 := uIcc_subset_Icc
      ⟨le_min hv.1 (p.hα0 i), (min_le_left _ _).trans hv.2⟩
      ⟨le_min hv.1 (p.hβ0 i), (min_le_left _ _).trans hv.2⟩ hu
    rw [hG u hu01, hG (p.α i) ⟨p.hα0 i, p.hα1 i⟩, hG (p.β i) ⟨p.hβ0 i, p.hβ1 i⟩]

private lemma kPoolAllocEffFormula_congr_on_Icc (M : Market) {K : ℕ} (p : KPoolParam K)
    {G₁ G₂ : ℝ → ℝ} (hG : ∀ u ∈ Icc (0 : ℝ) 1, G₁ u = G₂ u) :
    kPoolAllocEffFormula M K p G₁ = kPoolAllocEffFormula M K p G₂ := by
  unfold kPoolAllocEffFormula
  congr 1
  · apply intervalIntegral.integral_congr; intro u hu; dsimp only
    rw [hG u (uIcc_subset_Icc ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le p.hr1⟩ ⟨zero_le_one, le_rfl⟩ hu)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply intervalIntegral.integral_congr; intro u hu; dsimp only
    have hu01 := uIcc_subset_Icc
      ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le (p.hα1 i)⟩
      ⟨M.ha0.trans (le_max_left _ _), max_le M.ha1.le (p.hβ1 i)⟩ hu
    rw [hG u hu01, hG (p.α i) ⟨p.hα0 i, p.hα1 i⟩, hG (p.β i) ⟨p.hβ0 i, p.hβ1 i⟩]

private lemma kPoolRevFormula_congr_on_Icc (M : Market) {K : ℕ} (p : KPoolParam K)
    {G₁ G₂ : ℝ → ℝ} (hG : ∀ u ∈ Icc (0 : ℝ) 1, G₁ u = G₂ u) :
    kPoolRevFormula M K p G₁ = kPoolRevFormula M K p G₂ := by
  unfold kPoolRevFormula
  rw [hG p.r ⟨p.hr0, p.hr1⟩, hG M.a ⟨M.ha0, M.ha1.le⟩,
      kPoolSurplusFormula_congr_on_Icc M p hG ⟨zero_le_one, le_rfl⟩,
      kPoolSurplusFormula_congr_on_Icc M p hG ⟨M.ha0, M.ha1.le⟩,
      kPoolAllocEffFormula_congr_on_Icc M p hG]
  have hint_r : ∫ v in p.r..1, (G₁ v) ^ M.n = ∫ v in p.r..1, (G₂ v) ^ M.n := by
    apply intervalIntegral.integral_congr; intro v hv; dsimp only
    rw [hG v (uIcc_subset_Icc ⟨p.hr0, p.hr1⟩ ⟨zero_le_one, le_rfl⟩ hv)]
  have hsum_eq : (∑ i : Fin K, ((M.n : ℝ) * poolAvg M.n (G₁ (p.α i)) (G₁ (p.β i)) *
        (p.β i * G₁ (p.β i) - p.α i * G₁ (p.α i) - ∫ v in (p.α i)..(p.β i), G₁ v) -
      (p.β i * (G₁ (p.β i)) ^ M.n - p.α i * (G₁ (p.α i)) ^ M.n - ∫ v in (p.α i)..(p.β i), (G₁ v) ^ M.n))) =
    (∑ i : Fin K, ((M.n : ℝ) * poolAvg M.n (G₂ (p.α i)) (G₂ (p.β i)) *
        (p.β i * G₂ (p.β i) - p.α i * G₂ (p.α i) - ∫ v in (p.α i)..(p.β i), G₂ v) -
      (p.β i * (G₂ (p.β i)) ^ M.n - p.α i * (G₂ (p.α i)) ^ M.n - ∫ v in (p.α i)..(p.β i), (G₂ v) ^ M.n))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG (p.α i) ⟨p.hα0 i, p.hα1 i⟩, hG (p.β i) ⟨p.hβ0 i, p.hβ1 i⟩]
    have h1 : ∫ v in (p.α i)..(p.β i), G₁ v = ∫ v in (p.α i)..(p.β i), G₂ v :=
      intervalIntegral.integral_congr fun v hv => hG v (uIcc_subset_Icc ⟨p.hα0 i, p.hα1 i⟩ ⟨p.hβ0 i, p.hβ1 i⟩ hv)
    have h2 : ∫ v in (p.α i)..(p.β i), (G₁ v) ^ M.n = ∫ v in (p.α i)..(p.β i), (G₂ v) ^ M.n := by
      apply intervalIntegral.integral_congr; intro v hv; dsimp only
      rw [hG v (uIcc_subset_Icc ⟨p.hα0 i, p.hα1 i⟩ ⟨p.hβ0 i, p.hβ1 i⟩ hv)]
    rw [h1, h2]
  rw [hint_r, hsum_eq]

/-- **Closed graph of `srPayoffSet`** in `(Fin M.m → KPoolParam K) × (Fin M.m → ℝ)`. -/
theorem srPayoffSet_isClosed_graph (M : Market) (K : ℕ) :
    IsClosed {p : (Fin M.m → KPoolParam K) × (Fin M.m → ℝ) | p.2 ∈ srPayoffSet M K p.1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p₀ hseq hlim
  have hμ_lim : Tendsto (fun k => (seq k).1) atTop (𝓝 p₀.1) :=
    (continuous_fst.tendsto p₀).comp hlim
  have hu_lim : Tendsto (fun k => (seq k).2) atTop (𝓝 p₀.2) :=
    (continuous_snd.tendsto p₀).comp hlim
  choose θs hSRs hrevs using hseq
  -- Extract uniformly convergent subsequence of effective distributions via Arzelà–Ascoli (`isCompact_effDistSet`)
  have hcomp_pi : IsCompact (Set.univ.pi (fun _ : Fin M.m => EffDistSet M)) :=
    isCompact_univ_pi fun _ => isCompact_effDistSet M
  obtain ⟨G₀, hG₀_mem, φ, hφ_mono, hG_lim⟩ := hcomp_pi.isSeqCompact
    (x := fun k j => effDistToC M (θs k) j) (fun k j _ => effDistToC_mem M (θs k) j)
  have hG_lim_j : ∀ j, Tendsto (fun r => effDistToC M (θs (φ r)) j) atTop (𝓝 (G₀ j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp hG_lim
  have hμ_sub_j : ∀ j, Tendsto (fun r => (seq (φ r)).1 j) atTop (𝓝 (p₀.1 j)) :=
    fun j => ((continuous_apply j).tendsto p₀.1).comp (hμ_lim.comp hφ_mono.tendsto_atTop)
  have hG_sum : ∀ v : UnitI, ∑ j : Fin M.m, (1 - G₀ j v) = 1 - M.F v.1 := by
    intro v
    have h1 : Tendsto (fun r => ∑ j : Fin M.m, (1 - effDistToC M (θs (φ r)) j v)) atTop
        (𝓝 (∑ j : Fin M.m, (1 - G₀ j v))) :=
      tendsto_finset_sum' Finset.univ fun j _ =>
        tendsto_const_nhds.sub
          (by
            have h := ((continuous_extendUnitI_eval v.1).tendsto (G₀ j)).comp (hG_lim_j j)
            rw [extendUnitI_eq v.2, Subtype.eta] at h
            exact h.congr fun r => by dsimp only [Function.comp_apply]; rw [extendUnitI_eq v.2, Subtype.eta])
    have hconst : ∀ r, ∑ j : Fin M.m, (1 - effDistToC M (θs (φ r)) j v) = 1 - M.F v.1 := fun r =>
      effDist_sum_one_sub (θs (φ r)) v.2.2
    simp_rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨θstar, hθstar⟩ := exists_visitStrategy_of_effDistC M G₀ (fun j => hG₀_mem j (Set.mem_univ j)) hG_sum
  have hsurp_eq_f : ∀ (k : ℕ) (j : Fin M.m) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
      surplus M (kPoolMech ((seq k).1 j)) (effDist M (θs k) j) v =
        kPoolSurplusFormula M K ((seq k).1 j) (extendUnitI (effDistToC M (θs k) j)) v := by
    intro k j v hv
    rw [surplus_kPoolMech_eq M ((seq k).1 j) (θs k) j hv]
    exact kPoolSurplusFormula_congr_on_Icc M ((seq k).1 j)
      (fun u hu => by rw [extendUnitI_eq hu]; rfl) hv
  have hsurp_eq_star : ∀ (j : Fin M.m) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
      surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v =
        kPoolSurplusFormula M K (p₀.1 j) (extendUnitI (G₀ j)) v := by
    intro j v hv
    rw [surplus_kPoolMech_eq M (p₀.1 j) θstar j hv]
    exact kPoolSurplusFormula_congr_on_Icc M (p₀.1 j) (hθstar j) hv
  have hsurp_unif : ∀ ε > 0, ∃ R : ℕ, ∀ r ≥ R, ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      |surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v -
        surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v| < ε := by
    intro ε hε
    have hj : ∀ j : Fin M.m, ∃ R : ℕ, ∀ r ≥ R, ∀ v ∈ Icc (0 : ℝ) 1,
        |surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v -
          surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v| < ε := fun j => by
      obtain ⟨R, hR⟩ := tendsto_kPoolSurplusFormula_unif M K (hμ_sub_j j)
        (fun r => effDistToC_mem M (θs (φ r)) j) (hG₀_mem j (Set.mem_univ j)) (hG_lim_j j) ε hε
      exact ⟨R, fun r hr v hv => by rw [hsurp_eq_f (φ r) j v hv, hsurp_eq_star j v hv]; exact hR r hr v hv⟩
    choose Rj hRj using hj
    exact ⟨Finset.univ.sup Rj, fun r hr j v hv => hRj j r (le_trans (Finset.le_sup (Finset.mem_univ j)) hr) v hv⟩
  -- Limit of `∫_a^1 θ_j s_j f` and `∫_a^1 max_j s_j f`
  have hvisit_lim : ∀ j : Fin M.m,
      Tendsto (fun r => ∫ v in M.a..1, (θs (φ r)).θ j v *
          surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v * M.f v) atTop
        (𝓝 (∫ v in M.a..1, θstar.θ j v *
          surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * M.f v)) := by
    intro j
    have hrew_r : ∀ r, ∫ v in M.a..1, (θs (φ r)).θ j v *
          surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v * M.f v =
        kPoolSurplusFormula M K ((seq (φ r)).1 j) (extendUnitI (effDistToC M (θs (φ r)) j)) 1 -
        kPoolSurplusFormula M K ((seq (φ r)).1 j) (extendUnitI (effDistToC M (θs (φ r)) j)) M.a *
          extendUnitI (effDistToC M (θs (φ r)) j) M.a -
        kPoolAllocEffFormula M K ((seq (φ r)).1 j) (extendUnitI (effDistToC M (θs (φ r)) j)) := by
      intro r
      have hc : (fun v => (θs (φ r)).θ j v * surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v * M.f v) =
          (fun v => surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v * ((θs (φ r)).θ j v * M.f v)) := by
        ext v; ring
      have heq : ∀ u ∈ Icc (0 : ℝ) 1, effDist M (θs (φ r)) j u = extendUnitI (effDistToC M (θs (φ r)) j) u :=
        fun u hu => by rw [extendUnitI_eq hu]; rfl
      rw [hc, integral_surplus_mul_visit_eq, hsurp_eq_f (φ r) j 1 ⟨zero_le_one, le_rfl⟩,
          hsurp_eq_f (φ r) j M.a ⟨M.ha0, M.ha1.le⟩, heq M.a ⟨M.ha0, M.ha1.le⟩,
          integral_alloc_eff_kPoolMech_eq, kPoolAllocEffFormula_congr_on_Icc M ((seq (φ r)).1 j) heq]
    have hrew_star : ∫ v in M.a..1, θstar.θ j v *
          surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * M.f v =
        kPoolSurplusFormula M K (p₀.1 j) (extendUnitI (G₀ j)) 1 -
        kPoolSurplusFormula M K (p₀.1 j) (extendUnitI (G₀ j)) M.a * extendUnitI (G₀ j) M.a -
        kPoolAllocEffFormula M K (p₀.1 j) (extendUnitI (G₀ j)) := by
      have hc : (fun v => θstar.θ j v * surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * M.f v) =
          (fun v => surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * (θstar.θ j v * M.f v)) := by
        ext v; ring
      rw [hc, integral_surplus_mul_visit_eq, hsurp_eq_star j 1 ⟨zero_le_one, le_rfl⟩,
          hsurp_eq_star j M.a ⟨M.ha0, M.ha1.le⟩, hθstar j M.a ⟨M.ha0, M.ha1.le⟩,
          integral_alloc_eff_kPoolMech_eq, kPoolAllocEffFormula_congr_on_Icc M (p₀.1 j) (hθstar j)]
    simp_rw [hrew_r]; rw [hrew_star]
    have hsp : ∀ v ∈ Icc (0 : ℝ) 1,
        Tendsto (fun r => kPoolSurplusFormula M K ((seq (φ r)).1 j) (extendUnitI (effDistToC M (θs (φ r)) j)) v)
          atTop (𝓝 (kPoolSurplusFormula M K (p₀.1 j) (extendUnitI (G₀ j)) v)) := by
      intro v hv
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨R, hR⟩ := tendsto_kPoolSurplusFormula_unif M K (hμ_sub_j j)
        (fun r => effDistToC_mem M (θs (φ r)) j) (hG₀_mem j (Set.mem_univ j)) (hG_lim_j j) ε hε
      exact ⟨R, fun r hr => by rw [Real.dist_eq]; exact hR r hr v hv⟩
    have hGa : Tendsto (fun r => extendUnitI (effDistToC M (θs (φ r)) j) M.a) atTop
        (𝓝 (extendUnitI (G₀ j) M.a)) :=
      ((continuous_extendUnitI_eval M.a).tendsto (G₀ j)).comp (hG_lim_j j)
    exact ((hsp 1 ⟨zero_le_one, le_rfl⟩).sub ((hsp M.a ⟨M.ha0, M.ha1.le⟩).mul hGa)).sub
      (tendsto_kPoolAllocEff_and_rev M K (hμ_sub_j j)
        (fun r => effDistToC_mem M (θs (φ r)) j) (hG₀_mem j (Set.mem_univ j)) (hG_lim_j j)).1
  -- Limit of `∫_a^1 max_j s_j f`
  let S_of : (Fin M.m → KPoolParam K) → VisitStrategy M → ℝ → ℝ := fun μ θ v =>
    Finset.univ.sup' Finset.univ_nonempty (fun j => surplus M (kPoolMech (μ j)) (effDist M θ j) v)
  have hS_cont : ∀ μ θ, ContinuousOn (S_of μ θ) (Icc M.a 1) := by
    intro μ θ
    have hc : ∀ j, ContinuousOn (fun v => surplus M (kPoolMech (μ j)) (effDist M θ j) v) (Icc M.a 1) := fun j =>
      (surplus_continuousOn M (kPoolMech (μ j)) (effDist M θ j) (vs_effDist_monotoneOn θ j)
        (fun u hu => effDist_nonneg θ j hu) (fun u hu => effDist_le_one θ j hu)).mono Icc_subset_Iic_self
    have haux : ∀ (s : Finset (Fin M.m)) (hs : s.Nonempty),
        ContinuousOn (fun v => s.sup' hs (fun j => surplus M (kPoolMech (μ j)) (effDist M θ j) v)) (Icc M.a 1) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hc a
      | cons a t ha ht ih =>
        have : (fun v => (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩ (fun j => surplus M (kPoolMech (μ j)) (effDist M θ j) v)) =
            fun v => max (surplus M (kPoolMech (μ a)) (effDist M θ a) v)
              (t.sup' ht (fun j => surplus M (kPoolMech (μ j)) (effDist M θ j) v)) := by
          ext v; exact Finset.sup'_cons ht _
        rw [this]; exact (hc a).sup ih
    exact haux Finset.univ Finset.univ_nonempty
  have hS_lim : Tendsto (fun r => ∫ v in M.a..1, S_of (seq (φ r)).1 (θs (φ r)) v * M.f v) atTop
      (𝓝 (∫ v in M.a..1, S_of p₀.1 θstar v * M.f v)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨R, hR⟩ := hsurp_unif (ε / 2) (half_pos hε)
    refine ⟨R, fun r hr => ?_⟩
    have hi1 : IntervalIntegrable (fun v => S_of (seq (φ r)).1 (θs (φ r)) v * M.f v) volume M.a 1 :=
      ((hS_cont _ _).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    have hi2 : IntervalIntegrable (fun v => S_of p₀.1 θstar v * M.f v) volume M.a 1 :=
      ((hS_cont _ _).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
    have hsup_diff : ∀ {a b : Fin M.m → ℝ} {δ : ℝ}, (∀ j, |a j - b j| ≤ δ) →
        |Finset.univ.sup' Finset.univ_nonempty a - Finset.univ.sup' Finset.univ_nonempty b| ≤ δ := by
      intro a b δ hab; rw [abs_le]; constructor
      · have : Finset.univ.sup' Finset.univ_nonempty b ≤ Finset.univ.sup' Finset.univ_nonempty a + δ :=
          Finset.sup'_le _ _ fun j _ => by
            have h1 := hab j; rw [abs_sub_comm] at h1
            linarith [(le_abs_self _).trans h1, Finset.le_sup' a (Finset.mem_univ j)]
        linarith
      · have : Finset.univ.sup' Finset.univ_nonempty a ≤ Finset.univ.sup' Finset.univ_nonempty b + δ :=
          Finset.sup'_le _ _ fun j _ => by
            linarith [(le_abs_self _).trans (hab j), Finset.le_sup' b (Finset.mem_univ j)]
        linarith
    calc |∫ v in M.a..1, (S_of (seq (φ r)).1 (θs (φ r)) v * M.f v - S_of p₀.1 θstar v * M.f v)|
        ≤ ∫ v in M.a..1, |S_of (seq (φ r)).1 (θs (φ r)) v * M.f v - S_of p₀.1 θstar v * M.f v| :=
          intervalIntegral.abs_integral_le_integral_abs M.ha1.le
      _ ≤ ∫ v in M.a..1, (ε / 2) * M.f v := by
          apply intervalIntegral.integral_mono_on M.ha1.le (hi1.sub hi2).abs
            ((M.f_intervalIntegrable M.ha1.le le_rfl).const_mul _)
          intro v hv
          have hfnn := M.f_nonneg_Iic hv.2
          rw [← sub_mul, abs_mul, abs_of_nonneg hfnn]
          exact mul_le_mul_of_nonneg_right
            (hsup_diff fun j => (hR r hr j v ⟨M.ha0.trans hv.1, hv.2⟩).le) hfnn
      _ = ε / 2 := by
          rw [intervalIntegral.integral_const_mul, M.integral_f M.ha1.le le_rfl, M.hF_1, M.hF_a]; ring
      _ < ε := half_lt_self hε
  -- For each `r`, `IsSR` gives `∑ j, ∫ θ_j s_j f = ∫ S f`
  have hsr_eq_r : ∀ r, ∑ j : Fin M.m, ∫ v in M.a..1, (θs (φ r)).θ j v *
      surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v * M.f v =
      ∫ v in M.a..1, S_of (seq (φ r)).1 (θs (φ r)) v * M.f v := by
    intro r
    have hint_j : ∀ j : Fin M.m, IntervalIntegrable
        (fun v => (θs (φ r)).θ j v * surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v * M.f v)
        volume M.a 1 := fun j => by
      have hsc : ContinuousOn (surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j)) (uIcc M.a 1) := by
        rw [uIcc_of_le M.ha1.le]
        exact (surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ _)
          (fun u hu => effDist_nonneg _ _ hu) (fun u hu => effDist_le_one _ _ hu)).mono Icc_subset_Iic_self
      exact (((θs (φ r)).mul_f_intervalIntegrable j M.ha1.le le_rfl).continuousOn_mul hsc).congr_ae
        (Eventually.of_forall fun v => by ring)
    rw [← intervalIntegral.integral_finsetSum (fun j _ => hint_j j)]
    apply intervalIntegral.integral_congr_ae
    have hsr := hSRs (φ r)
    unfold IsSR at hsr
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hsr
    filter_upwards [hsr] with v hv hmem
    rw [uIoc_of_le M.ha1.le] at hmem
    have hv_Icc : v ∈ Icc M.a 1 := ⟨hmem.1.le, hmem.2⟩
    have hv_sr := hv hv_Icc
    have hsum_s : ∑ j : Fin M.m, (θs (φ r)).θ j v *
        surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v =
        S_of (seq (φ r)).1 (θs (φ r)) v := by
      have heq_j : ∀ j : Fin M.m, (θs (φ r)).θ j v *
          surplus M (kPoolMech ((seq (φ r)).1 j)) (effDist M (θs (φ r)) j) v =
          (θs (φ r)).θ j v * S_of (seq (φ r)).1 (θs (φ r)) v := by
        intro j
        rcases eq_or_lt_of_le ((θs (φ r)).hnonneg j v) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · congr 1
          exact le_antisymm (Finset.le_sup' (fun k => surplus M (kPoolMech ((seq (φ r)).1 k)) (effDist M (θs (φ r)) k) v)
            (Finset.mem_univ j)) (Finset.sup'_le _ _ fun k _ => hv_sr j k hpos)
      simp_rw [heq_j, ← Finset.sum_mul, (θs (φ r)).hsum v hv_Icc, one_mul]
    simp_rw [← Finset.sum_mul, hsum_s]
  have hsr_eq_star : ∑ j : Fin M.m, ∫ v in M.a..1, θstar.θ j v *
      surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * M.f v =
      ∫ v in M.a..1, S_of p₀.1 θstar v * M.f v :=
    tendsto_nhds_unique
      ((tendsto_finset_sum' Finset.univ fun j _ => hvisit_lim j).congr fun r => hsr_eq_r r)
      hS_lim
  -- Deduce `IsSR M (fun j => kPoolMech (p₀.1 j)) θstar` from the integral equality
  have hSR_star : IsSR M (fun j => kPoolMech (p₀.1 j)) θstar := by
    have hint_j : ∀ j : Fin M.m, IntervalIntegrable
        (fun v => θstar.θ j v * surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * M.f v) volume M.a 1 := fun j => by
      have hsc : ContinuousOn (surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j)) (uIcc M.a 1) := by
        rw [uIcc_of_le M.ha1.le]
        exact (surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ _)
          (fun u hu => effDist_nonneg _ _ hu) (fun u hu => effDist_le_one _ _ hu)).mono Icc_subset_Iic_self
      exact ((θstar.mul_f_intervalIntegrable j M.ha1.le le_rfl).continuousOn_mul hsc).congr_ae
        (Eventually.of_forall fun v => by ring)
    have hint_S : IntervalIntegrable (fun v => S_of p₀.1 θstar v * M.f v) volume M.a 1 :=
      ((hS_cont p₀.1 θstar).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    let gap : ℝ → ℝ := fun v =>
      (S_of p₀.1 θstar v - ∑ j : Fin M.m, θstar.θ j v *
        surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v) * M.f v
    have hgap_eq : gap = fun v => S_of p₀.1 θstar v * M.f v -
        ∑ j : Fin M.m, θstar.θ j v * surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * M.f v := by
      ext v; dsimp only [gap]; rw [sub_mul, Finset.sum_mul]
    have hsum_j_ivl : IntervalIntegrable (fun v => ∑ j : Fin M.m,
        θstar.θ j v * surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v * M.f v) volume M.a 1 :=
      intervalIntegrable_finset_sum' Finset.univ fun j _ => hint_j j
    have hgap_int : IntegrableOn gap (Icc M.a 1) volume := by
      refine IntegrableOn.congr_set_ae ?_ Ioc_ae_eq_Icc.symm
      rw [hgap_eq]
      exact (hint_S.sub hsum_j_ivl).1
    have hgap_nn : ∀ v ∈ Icc M.a 1, 0 ≤ gap v := fun v hv => by
      dsimp only [gap]
      apply mul_nonneg _ (M.hf_pos v hv).le
      have hle : ∑ j : Fin M.m, θstar.θ j v * surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v ≤
          ∑ j : Fin M.m, θstar.θ j v * S_of p₀.1 θstar v :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k => surplus M (kPoolMech (p₀.1 k)) (effDist M θstar k) v) (Finset.mem_univ j))
          (θstar.hnonneg j v)
      rw [← Finset.sum_mul, θstar.hsum v hv, one_mul] at hle; linarith
    have hgap_zero_int : ∫ v in Icc M.a 1, gap v = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le M.ha1.le,
          hgap_eq, intervalIntegral.integral_sub hint_S hsum_j_ivl,
          intervalIntegral.integral_finsetSum (fun j _ => hint_j j), hsr_eq_star, sub_self]
    have hgap_ae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc M.a 1)] gap := by
      change ∀ᵐ v ∂(volume.restrict (Icc M.a 1)), 0 ≤ gap v
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall hgap_nn
    have hgap_ae : ∀ᵐ v ∂(volume.restrict (Icc M.a 1)), gap v = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hgap_ae_nn hgap_int).mp hgap_zero_int
    have hmem_ae : ∀ᵐ v ∂(volume.restrict (Icc M.a 1)), v ∈ Icc M.a 1 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hgap_ae, hmem_ae] with v hv hvIcc j k hjpos
    have hdiff0 : S_of p₀.1 θstar v - ∑ i : Fin M.m, θstar.θ i v *
        surplus M (kPoolMech (p₀.1 i)) (effDist M θstar i) v = 0 :=
      (mul_eq_zero.mp hv).resolve_right (M.hf_pos v hvIcc).ne'
    have hsum0 : ∑ i : Fin M.m, θstar.θ i v *
        (S_of p₀.1 θstar v - surplus M (kPoolMech (p₀.1 i)) (effDist M θstar i) v) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, θstar.hsum v hvIcc, one_mul]
      linarith
    have hterm0 : θstar.θ j v * (S_of p₀.1 θstar v - surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (θstar.hnonneg i v)
        (sub_nonneg.mpr (Finset.le_sup' (fun l => surplus M (kPoolMech (p₀.1 l)) (effDist M θstar l) v)
          (Finset.mem_univ i))))).mp hsum0 j (Finset.mem_univ j)
    have hjs : surplus M (kPoolMech (p₀.1 j)) (effDist M θstar j) v = S_of p₀.1 θstar v := by
      have := (mul_eq_zero.mp hterm0).resolve_left hjpos.ne'; linarith
    rw [hjs]
    exact Finset.le_sup' (fun l => surplus M (kPoolMech (p₀.1 l)) (effDist M θstar l) v) (Finset.mem_univ k)
  -- Finally, show `p₀.2 j = sellerRev M (kPoolMech (p₀.1 j)) θstar j` for every `j`!
  refine ⟨θstar, hSR_star, fun j => ?_⟩
  have hrev_lim : Tendsto (fun r => (seq (φ r)).2 j) atTop
      (𝓝 (sellerRev M (kPoolMech (p₀.1 j)) θstar j)) := by
    have hrev_r : ∀ r, (seq (φ r)).2 j =
        kPoolRevFormula M K ((seq (φ r)).1 j) (extendUnitI (effDistToC M (θs (φ r)) j)) := by
      intro r
      rw [hrevs (φ r) j, sellerRev_kPoolMech_eq]
      exact kPoolRevFormula_congr_on_Icc M ((seq (φ r)).1 j) (fun u hu => by rw [extendUnitI_eq hu]; rfl)
    have hrev_star : sellerRev M (kPoolMech (p₀.1 j)) θstar j =
        kPoolRevFormula M K (p₀.1 j) (extendUnitI (G₀ j)) := by
      rw [sellerRev_kPoolMech_eq]
      exact kPoolRevFormula_congr_on_Icc M (p₀.1 j) (hθstar j)
    simp_rw [hrev_r]; rw [hrev_star]
    exact (tendsto_kPoolAllocEff_and_rev M K (hμ_sub_j j)
      (fun r => effDistToC_mem M (θs (φ r)) j) (hG₀_mem j (Set.mem_univ j)) (hG_lim_j j)).2
  exact tendsto_nhds_unique (((continuous_apply j).tendsto p₀.2).comp (hu_lim.comp hφ_mono.tendsto_atTop)) hrev_lim

/-- Carathéodory representation in `ℝ^m`: every point of `convexHull ℝ S` is a convex
combination of `M.m + 1` points of `S`. -/
private lemma caratheodory_fin_rep {m : ℕ} {S : Set (Fin m → ℝ)} {u : Fin m → ℝ}
    (hu : u ∈ convexHull ℝ S) :
    ∃ (w : Fin (m + 1) → ℝ) (z : Fin (m + 1) → (Fin m → ℝ)),
      w ∈ stdSimplex m ∧ (∀ k, z k ∈ S) ∧ ∑ k : Fin (m + 1), w k • z k = u := by
  rw [convexHull_eq_union] at hu
  simp only [mem_iUnion, exists_prop] at hu
  obtain ⟨t, hts, hind, hut⟩ := hu
  rw [Finset.convexHull_eq] at hut
  obtain ⟨f, hf_nn, hf_sum, rfl⟩ := hut
  have hcard : t.card ≤ m + 1 := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → Fin m → ℝ))) ≤ m := by
      calc Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → Fin m → ℝ)))
          ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
        _ = m := by simp
    have hcard_eq : Fintype.card t = t.card := Fintype.card_coe t
    omega
  have ht_ne : t.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty; simp at hf_sum
  obtain ⟨x₀, hx₀⟩ := ht_ne
  let e' : Fin t.card ≃ {x // x ∈ t} := t.equivFin.symm
  let w : Fin (m + 1) → ℝ := fun k =>
    if hk : k.val < t.card then f (e' ⟨k.val, hk⟩).1 else 0
  let z : Fin (m + 1) → (Fin m → ℝ) := fun k =>
    if hk : k.val < t.card then (e' ⟨k.val, hk⟩).1 else x₀
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by
    dsimp only [w]; split_ifs with hk
    · exact hf_nn _ (e' ⟨k.val, hk⟩).2
    · exact le_rfl
  let emb : Fin t.card ↪ Fin (m + 1) := Fin.castLEEmb hcard
  have hsum_w : ∑ k : Fin (m + 1), w k = ∑ x ∈ t, f x := by
    have h1 : ∑ k : Fin (m + 1), w k = ∑ k ∈ Finset.univ.map emb, w k := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hk
      have hge : ¬ k.val < t.card := fun hlt => hk ⟨k.val, hlt⟩ (Fin.ext rfl)
      simp [w, hge]
    rw [h1, Finset.sum_map]
    have h2 : ∑ i : Fin t.card, w (emb i) = ∑ i : Fin t.card, f (e' i).1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if hk : i.val < t.card then f (e' ⟨i.val, hk⟩).1 else 0) = f (e' i).1
      simp only [i.isLt, ↓reduceDIte, Fin.eta]
    rw [h2, ← Finset.sum_coe_sort t f]
    exact Equiv.sum_comp e' (fun x : {y // y ∈ t} => f x.1)
  have hsum_z : ∑ k : Fin (m + 1), w k • z k = ∑ x ∈ t, f x • x := by
    have h1 : ∑ k : Fin (m + 1), w k • z k = ∑ k ∈ Finset.univ.map emb, w k • z k := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hk
      have hge : ¬ k.val < t.card := fun hlt => hk ⟨k.val, hlt⟩ (Fin.ext rfl)
      simp [w, hge]
    rw [h1, Finset.sum_map]
    have h2 : ∑ i : Fin t.card, w (emb i) • z (emb i) = ∑ i : Fin t.card, f (e' i).1 • (e' i).1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if hk : i.val < t.card then f (e' ⟨i.val, hk⟩).1 else 0) •
        (if hk : i.val < t.card then (e' ⟨i.val, hk⟩).1 else x₀) = f (e' i).1 • (e' i).1
      simp only [i.isLt, ↓reduceDIte, Fin.eta]
    rw [h2, ← Finset.sum_coe_sort t (fun x => f x • x)]
    exact Equiv.sum_comp e' (fun x : {y // y ∈ t} => f x.1 • x.1)
  refine ⟨w, z, ⟨hw_nn, hsum_w.trans hf_sum⟩, fun k => ?_, ?_⟩
  · dsimp only [z]; split_ifs with hk
    · exact hts (e' ⟨k.val, hk⟩).2
    · exact hts hx₀
  · rw [hsum_z, t.centerMass_eq_of_sum_1 id hf_sum]; rfl

/-- **Closed graph of `srPayoffConv`** in `(Fin M.m → KPoolParam K) × (Fin M.m → ℝ)`. -/
theorem srPayoffConv_isClosed_graph (M : Market) (K : ℕ) :
    IsClosed {p : (Fin M.m → KPoolParam K) × (Fin M.m → ℝ) | p.2 ∈ srPayoffConv M K p.1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p₀ hseq hlim
  have hμ_lim : Tendsto (fun k => (seq k).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hlim
  have hu_lim : Tendsto (fun k => (seq k).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hlim
  choose ws zs hws hzs hrep using fun k => caratheodory_fin_rep (hseq k)
  have hcomp : IsCompact ((stdSimplex M.m) ×ˢ Set.univ.pi (fun _ : Fin (M.m + 1) => payoffBox M)) :=
    (isCompact_stdSimplex M.m).prod (isCompact_univ_pi fun _ => isCompact_payoffBox M)
  obtain ⟨⟨w₀, z₀⟩, ⟨hw₀, hz₀⟩, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact
    (x := fun k => (ws k, zs k))
    (fun k => ⟨hws k, fun i _ => srPayoffSet_subset_payoffBox M K (seq k).1 (hzs k i)⟩)
  have hw_lim : Tendsto (fun r => ws (φ r)) atTop (𝓝 w₀) := (continuous_fst.tendsto _).comp hφ_lim
  have hz_lim : ∀ i, Tendsto (fun r => zs (φ r) i) atTop (𝓝 (z₀ i)) := fun i =>
    ((continuous_apply i).tendsto z₀).comp ((continuous_snd.tendsto _).comp hφ_lim)
  have hz₀_mem : ∀ i, z₀ i ∈ srPayoffSet M K p₀.1 := fun i =>
    (srPayoffSet_isClosed_graph M K).mem_of_tendsto
      ((hμ_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds (hz_lim i))
      (Eventually.of_forall fun r => hzs (φ r) i)
  have hcomb_lim : Tendsto (fun r => ∑ i : Fin (M.m + 1), ws (φ r) i • zs (φ r) i) atTop
      (𝓝 (∑ i : Fin (M.m + 1), w₀ i • z₀ i)) :=
    tendsto_finset_sum' Finset.univ fun i _ =>
      (((continuous_apply i).tendsto w₀).comp hw_lim).smul (hz_lim i)
  have hp₀_eq : ∑ i : Fin (M.m + 1), w₀ i • z₀ i = p₀.2 :=
    tendsto_nhds_unique (hcomb_lim.congr fun r => hrep (φ r)) (hu_lim.comp hφ_mono.tendsto_atTop)
  change p₀.2 ∈ srPayoffConv M K p₀.1
  rw [← hp₀_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw₀.1 i) hw₀.2 (fun i _ => subset_convexHull ℝ _ (hz₀_mem i))

/-- Each `srPayoffConv M K μ` is compact. -/
theorem srPayoffConv_compact (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    IsCompact (srPayoffConv M K μ) := by
  refine (isCompact_payoffBox M).of_isClosed_subset ?_ (srPayoffConv_subset_payoffBox M K μ)
  have heq : srPayoffConv M K μ = (fun u => (μ, u)) ⁻¹'
      {p : (Fin M.m → KPoolParam K) × (Fin M.m → ℝ) | p.2 ∈ srPayoffConv M K p.1} := rfl
  rw [heq]
  exact (srPayoffConv_isClosed_graph M K).preimage (continuous_const.prodMk continuous_id)

/-! ### Section 2.4: Product Probability Measures, Weak Convergence, and Disintegration Helpers -/

/-- Product of two `ProbabilityMeasure`s. -/
noncomputable def prodProb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : ProbabilityMeasure (X × Y) :=
  ⟨(μ : Measure X).prod (ν : Measure Y), inferInstance⟩

/-- Finite product of `ProbabilityMeasure`s indexed by `Fin m`. -/
noncomputable def piProb {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Fin m → ProbabilityMeasure X) : ProbabilityMeasure (Fin m → X) :=
  ⟨Measure.pi (fun i => (μ i : Measure X)), inferInstance⟩

/-- Dirac `ProbabilityMeasure`. -/
noncomputable def diracProb {X : Type*} [MeasurableSpace X] (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

lemma tendsto_diracProb {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSingletonClass X]
    {xs : ℕ → X} {x₀ : X} (hx : Tendsto xs atTop (𝓝 x₀)) :
    Tendsto (fun k => diracProb (xs k)) atTop (𝓝 (diracProb x₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have h1 : ∀ k, ∫ x, g x ∂(diracProb (xs k) : Measure X) = g (xs k) := fun k => by
    change ∫ x, g x ∂Measure.dirac (xs k) = g (xs k); rw [integral_dirac]
  have h0 : ∫ x, g x ∂(diracProb x₀ : Measure X) = g x₀ := by
    change ∫ x, g x ∂Measure.dirac x₀ = g x₀; rw [integral_dirac]
  simp_rw [h1, h0]
  exact (g.continuous.tendsto x₀).comp hx

/-- Weak convergence of 2-factor product probability measures on compact metric Borel spaces. -/
lemma tendsto_prodProb {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {νs : ℕ → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν)) :
    Tendsto (fun k => prodProb (μs k) (νs k)) atTop (𝓝 (prodProb μ ν)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint : ∀ (α : ProbabilityMeasure X) (β : ProbabilityMeasure Y),
      Integrable f ((α : Measure X).prod (β : Measure Y)) := fun α β =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : ∀ (α : ProbabilityMeasure X) (β : ProbabilityMeasure Y),
      ∫ p, f p ∂(prodProb α β : Measure (X × Y)) =
        ∫ x, (∫ y, f (x, y) ∂(β : Measure Y)) ∂(α : Measure X) := fun α β =>
    MeasureTheory.integral_prod f (hint α β)
  simp_rw [hrew]
  let Istar : X → ℝ := fun x => ∫ y, f (x, y) ∂(ν : Measure Y)
  let Iseq : ℕ → X → ℝ := fun k x => ∫ y, f (x, y) ∂(νs k : Measure Y)
  have hIstar_cont : Continuous Istar := continuous_integral_param f.continuous ν
  have hI_unif := tendsto_integral_param_uniform f.continuous hν
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨R₁, hR₁⟩ := hI_unif (ε / 2) (half_pos hε)
  let gstar : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨Istar, hIstar_cont⟩
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) gstar))
    (ε / 2) (half_pos hε)
  refine ⟨max R₁ R₂, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hi1 : Integrable (Iseq k) (μs k : Measure X) :=
    (continuous_integral_param f.continuous (νs k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable Istar (μs k : Measure X) :=
    hIstar_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : |(∫ x, Iseq k x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μs k : Measure X))| ≤ ε / 2 := by
    rw [← integral_sub hi1 hi2]
    calc |∫ x, (Iseq k x - Istar x) ∂(μs k : Measure X)|
        ≤ ∫ x, |Iseq k x - Istar x| ∂(μs k : Measure X) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => Iseq k x - Istar x)
      _ ≤ ∫ _x, (ε / 2) ∂(μs k : Measure X) :=
          integral_mono (hi1.sub hi2).abs (integrable_const _)
            (fun x => (hR₁ k (le_trans (le_max_left _ _) hk) x).le)
      _ = ε / 2 := by simp
  have h2 : |(∫ x, Istar x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μ : Measure X))| < ε / 2 := by
    simpa [Real.dist_eq, gstar] using hR₂ k (le_trans (le_max_right _ _) hk)
  have htri := abs_add_le
    ((∫ x, Iseq k x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μs k : Measure X)))
    ((∫ x, Istar x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μ : Measure X)))
  have heq : (∫ x, Iseq k x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μ : Measure X)) =
      ((∫ x, Iseq k x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μs k : Measure X))) +
      ((∫ x, Istar x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μ : Measure X))) := by ring
  change |(∫ x, Iseq k x ∂(μs k : Measure X)) - (∫ x, Istar x ∂(μ : Measure X))| < ε
  rw [heq]; linarith

/-- Weak convergence of finite product probability measures on compact metric Borel spaces. -/
lemma tendsto_piProb {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    ∀ (m : ℕ) {μs : ℕ → Fin m → ProbabilityMeasure X} {μ : Fin m → ProbabilityMeasure X},
      (∀ i : Fin m, Tendsto (fun k => μs k i) atTop (𝓝 (μ i))) →
      Tendsto (fun k => piProb (μs k)) atTop (𝓝 (piProb μ)) := by
  intro m
  induction m with
  | zero =>
    intro μs μ _
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hconst : ∀ ν : ProbabilityMeasure (Fin 0 → X),
        ∫ x, f x ∂(ν : Measure (Fin 0 → X)) = f Fin.elim0 := fun ν => by
      have heq : (fun x : Fin 0 → X => f x) = fun _ => f Fin.elim0 := by
        ext x; congr 1; ext i; exact i.elim0
      rw [heq]; simp
    simp_rw [hconst]; exact tendsto_const_nhds
  | succ m ih =>
    intro μs μ hμ
    let consMap : X × (Fin m → X) → (Fin (m + 1) → X) := fun p => Fin.cons p.1 p.2
    have hcons_cont : Continuous consMap := by
      refine continuous_pi fun j => ?_
      refine Fin.cases ?_ ?_ j
      · simpa [consMap] using continuous_fst
      · intro i
        change Continuous (fun p : X × (Fin m → X) => p.2 i)
        exact (continuous_apply i).comp continuous_snd
    have hpi_eq : ∀ ν : Fin (m + 1) → ProbabilityMeasure X,
        piProb ν = (prodProb (ν 0) (piProb (fun i : Fin m => ν i.succ))).map consMap := by
      intro ν
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.pi (fun i => (ν i : Measure X)) =
        Measure.map consMap ((ν 0 : Measure X).prod (Measure.pi fun i : Fin m => (ν i.succ : Measure X)))
      refine Measure.pi_eq (μ := fun i => (ν i : Measure X)) fun S hS => ?_
      rw [Measure.map_apply hcons_cont.measurable (MeasurableSet.univ_pi hS)]
      have hpre : consMap ⁻¹' Set.univ.pi S = (S 0) ×ˢ Set.univ.pi (fun i : Fin m => S i.succ) := by
        ext ⟨x, y⟩
        simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod, consMap]
        constructor
        · intro h
          exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
        · rintro ⟨h0, hs⟩ j
          exact Fin.cases (by simpa using h0) (fun i => by simpa using hs i) j
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]
    simp_rw [hpi_eq]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (tendsto_prodProb (hμ 0) (ih fun i => hμ i.succ)) hcons_cont

/-- Pushing forward `πσ` by `μ ↦ Function.update μ 0 x₀` yields `δ_{x₀} ⊗ σ^{⊗(m-1)}`. -/
lemma map_update_zero_piProb {X : Type*} [MeasurableSpace X] {m : ℕ} [NeZero m]
    (σ : ProbabilityMeasure X) (x₀ : X) :
    Measure.map (fun μ : Fin m → X => Function.update μ 0 x₀) (piProb (fun _ : Fin m => σ) : Measure (Fin m → X)) =
      (piProb (fun j : Fin m => if j = 0 then diracProb x₀ else σ) : Measure (Fin m → X)) := by
  have hmeas : Measurable (fun μ : Fin m → X => Function.update μ 0 x₀) := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = 0
    · subst hj; simp
    · simpa [hj] using measurable_pi_apply j
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS)]
  have hpre : (fun μ : Fin m → X => Function.update μ 0 x₀) ⁻¹' Set.univ.pi S =
      if x₀ ∈ S 0 then Set.univ.pi (fun j => if j = 0 then Set.univ else S j) else ∅ := by
    split_ifs with hx₀
    · ext μ; simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
      constructor
      · intro h j; by_cases hj : j = 0
        · simp [hj]
        · simpa [hj] using h j
      · intro h j; by_cases hj : j = 0
        · subst hj; simpa using hx₀
        · simpa [hj] using h j
    · ext μ; simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_empty_iff_false, iff_false]
      intro h; exact hx₀ (by simpa using h 0)
  rw [hpre]
  split_ifs with hx₀
  · change Measure.pi (fun _ : Fin m => (σ : Measure X))
        (Set.univ.pi fun j => if j = 0 then Set.univ else S j) = _
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp [diracProb, Measure.dirac_apply' _ (hS 0), hx₀]
    · simp [hj]
  · simp only [measure_empty]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin m)) ?_
    simp [diracProb, Measure.dirac_apply' _ (hS 0), hx₀]

/-- Pushing forward `σ ⊗ πσ` by `(x₀, μ) ↦ Function.update μ 0 x₀` yields `πσ`. -/
lemma map_prod_update_zero_piProb {X : Type*} [MeasurableSpace X] {m : ℕ} [NeZero m]
    (σ : ProbabilityMeasure X) :
    Measure.map (fun p : X × (Fin m → X) => Function.update p.2 0 p.1)
      ((σ : Measure X).prod (piProb (fun _ : Fin m => σ) : Measure (Fin m → X))) =
      (piProb (fun _ : Fin m => σ) : Measure (Fin m → X)) := by
  have hmeas : Measurable (fun p : X × (Fin m → X) => Function.update p.2 0 p.1) := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = 0
    · subst hj; simpa using measurable_fst
    · have hfn : (fun p : X × (Fin m → X) => Function.update p.2 0 p.1 j) = fun p => p.2 j := by
        funext p; simp [hj]
      rw [hfn]; exact (measurable_pi_apply j).comp measurable_snd
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS)]
  have hpre : (fun p : X × (Fin m → X) => Function.update p.2 0 p.1) ⁻¹' Set.univ.pi S =
      (S 0) ×ˢ Set.univ.pi (fun j => if j = 0 then Set.univ else S j) := by
    ext ⟨x, μ⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h 0, fun j => ?_⟩
      by_cases hj : j = 0
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨hx, hμ⟩ j
      by_cases hj : j = 0
      · subst hj; simpa using hx
      · simpa [hj] using hμ j
  rw [hpre, Measure.prod_prod]
  change (σ : Measure X) (S 0) * Measure.pi (fun _ : Fin m => (σ : Measure X))
      (Set.univ.pi fun j => if j = 0 then Set.univ else S j) = _
  rw [Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ (fun j => (σ : Measure X) (S j)) (Finset.mem_univ 0),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => (σ : Measure X) (if j = 0 then Set.univ else S j)) (Finset.mem_univ 0)]
  simp only [↓reduceIte, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [(Finset.mem_erase.mp hj).1]

/-- Permutation invariance of symmetric product measure `piProb (fun _ => σ)`. -/
lemma map_comp_perm_piProb {X : Type*} [MeasurableSpace X] {m : ℕ}
    (σ : ProbabilityMeasure X) (π : Equiv.Perm (Fin m)) :
    Measure.map (fun μ : Fin m → X => μ ∘ π) (piProb (fun _ : Fin m => σ) : Measure (Fin m → X)) =
      (piProb (fun _ : Fin m => σ) : Measure (Fin m → X)) := by
  have hmeas : Measurable (fun μ : Fin m → X => μ ∘ π) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (π j)
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hS)]
  have hpre : (fun μ : Fin m → X => μ ∘ π) ⁻¹' Set.univ.pi S = Set.univ.pi (fun j => S (π.symm j)) := by
    ext μ; simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Function.comp_apply]
    exact ⟨fun h j => by simpa using h (π.symm j), fun h j => by simpa using h (π j)⟩
  rw [hpre]
  change Measure.pi (fun _ : Fin m => (σ : Measure X)) (Set.univ.pi fun j => S (π.symm j)) = _
  rw [Measure.pi_pi]
  exact Equiv.prod_comp π.symm (fun j => (σ : Measure X) (S j))

/-- Hahn–Banach barycenter lemma: the Bochner integral of a probability measure supported on a
compact convex subset `S ⊆ (Fin m → ℝ)` lies in `S`. -/
lemma integral_mem_of_ae_mem_compact_convex {m : ℕ} {S : Set (Fin m → ℝ)}
    (hSc : IsCompact S) (hSconv : Convex ℝ S)
    {ν : Measure (Fin m → ℝ)} [IsProbabilityMeasure ν] (hsupp : ν Sᶜ = 0) :
    (∫ u, u ∂ν) ∈ S := by
  by_contra hnot
  obtain ⟨L, t, hLt, hLx⟩ := geometric_hahn_banach_point_closed hSconv hSc.isClosed hnot
  obtain ⟨C, hC⟩ := hSc.isBounded.subset_closedBall (0 : Fin m → ℝ)
  have hint : Integrable (id : (Fin m → ℝ) → (Fin m → ℝ)) ν := by
    refine Integrable.of_bound aestronglyMeasurable_id (max C 0) ?_
    have hae : ∀ᵐ u ∂ν, u ∈ S := by rw [ae_iff]; exact hsupp
    filter_upwards [hae] with u hu
    have hball : ‖u‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hu
    exact hball.trans (le_max_left _ _)
  have hL_comm : L (∫ u, u ∂ν) = ∫ u, L u ∂ν := (L.integral_comp_comm hint).symm
  have hL_ge : t ≤ ∫ u, L u ∂ν := by
    have hae : ∀ᵐ u ∂ν, t ≤ L u := by
      have hm : ∀ᵐ u ∂ν, u ∈ S := by rw [ae_iff]; exact hsupp
      filter_upwards [hm] with u hu using (hLx u hu).le
    calc t = ∫ _u, t ∂ν := by simp
      _ ≤ ∫ u, L u ∂ν :=
          integral_mono_ae (integrable_const t) (L.integrable_comp hint) hae
  linarith

/-- If a bounded measurable function `h` on a compact metric Borel space satisfies
`∫ φ * h ∂σ = v * ∫ φ ∂σ` for every continuous `φ`, then `h = v` `σ`-a.e. -/
lemma ae_eq_const_of_forall_continuous_mul_integral_eq {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : ProbabilityMeasure X) {h : X → ℝ} (hh_meas : Measurable h) {C : ℝ} (hbd : ∀ x, |h x| ≤ C)
    (v : ℝ) (heq : ∀ φ : C(X, ℝ), ∫ x, φ x * h x ∂(σ : Measure X) = v * ∫ x, φ x ∂(σ : Measure X)) :
    h =ᵐ[(σ : Measure X)] fun _ => v := by
  let g : X → ℝ := fun x => h x - v
  let gpos : X → ℝ := fun x => max 0 (g x)
  let gneg : X → ℝ := fun x => max 0 (-g x)
  have hg_meas : Measurable g := hh_meas.sub measurable_const
  have hgpos_meas : Measurable gpos := measurable_const.max hg_meas
  have hgneg_meas : Measurable gneg := measurable_const.max hg_meas.neg
  have hg_bd : ∀ x, |g x| ≤ C + |v| := fun x => by
    calc |h x - v| ≤ |h x| + |v| := abs_sub _ _
      _ ≤ C + |v| := by linarith [hbd x]
  have hC0 : 0 ≤ C + |v| := (abs_nonneg _).trans (hg_bd (Classical.choice σ.nonempty))
  have hgpos_int : Integrable gpos (σ : Measure X) :=
    Integrable.of_bound hgpos_meas.aestronglyMeasurable (C + |v|) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le hC0 ((le_abs_self _).trans (hg_bd x)))
  have hgneg_int : Integrable gneg (σ : Measure X) :=
    Integrable.of_bound hgneg_meas.aestronglyMeasurable (C + |v|) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le hC0 ((le_abs_self _).trans (by rw [abs_neg]; exact hg_bd x)))
  let μ₁ : Measure X := (σ : Measure X).withDensity (fun x => ENNReal.ofReal (gpos x))
  let μ₂ : Measure X := (σ : Measure X).withDensity (fun x => ENNReal.ofReal (gneg x))
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgpos_int (Eventually.of_forall fun x => le_max_left _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have hfin₂ : IsFiniteMeasure μ₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgneg_int (Eventually.of_forall fun x => le_max_left _ _)]
    exact ENNReal.ofReal_lt_top⟩
  have hfm_eq : (⟨μ₁, hfin₁⟩ : FiniteMeasure X) = ⟨μ₂, hfin₂⟩ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro φ
    have h1 : ∫ x, φ x ∂μ₁ = ∫ x, φ x * gpos x ∂(σ : Measure X) := by
      rw [integral_withDensity_eq_integral_toReal_smul hgpos_meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [gpos]; rw [ENNReal.toReal_ofReal (le_max_left _ _), smul_eq_mul, mul_comm]
    have h2 : ∫ x, φ x ∂μ₂ = ∫ x, φ x * gneg x ∂(σ : Measure X) := by
      rw [integral_withDensity_eq_integral_toReal_smul hgneg_meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [gneg]; rw [ENNReal.toReal_ofReal (le_max_left _ _), smul_eq_mul, mul_comm]
    change ∫ x, φ x ∂μ₁ = ∫ x, φ x ∂μ₂
    rw [h1, h2]
    have hφ_int_p : Integrable (fun x => φ x * gpos x) (σ : Measure X) :=
      Integrable.of_bound (φ.continuous.measurable.mul hgpos_meas).aestronglyMeasurable (‖φ‖ * (C + |v|))
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          refine mul_le_mul (φ.norm_coe_le_norm x) ?_ (norm_nonneg _) (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le hC0 ((le_abs_self _).trans (hg_bd x)))
    have hφ_int_n : Integrable (fun x => φ x * gneg x) (σ : Measure X) :=
      Integrable.of_bound (φ.continuous.measurable.mul hgneg_meas).aestronglyMeasurable (‖φ‖ * (C + |v|))
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          refine mul_le_mul (φ.norm_coe_le_norm x) ?_ (norm_nonneg _) (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le hC0 ((le_abs_self _).trans (by rw [abs_neg]; exact hg_bd x)))
    have hdiff0 : ∫ x, (φ x * gpos x - φ x * gneg x) ∂(σ : Measure X) = 0 := by
      have hrew : (fun x => φ x * gpos x - φ x * gneg x) = fun x => φ x * h x - v * φ x := by
        ext x; dsimp only [gpos, gneg, g]
        rcases le_total 0 (h x - v) with hle | hle
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
      have hint_h : Integrable (fun x => φ x * h x) (σ : Measure X) :=
        Integrable.of_bound (φ.continuous.measurable.mul hh_meas).aestronglyMeasurable (‖φ‖ * max C 0)
          (Eventually.of_forall fun x => by
            rw [norm_mul]
            exact mul_le_mul (φ.norm_coe_le_norm x) ((hbd x).trans (le_max_left _ _))
              (norm_nonneg _) (norm_nonneg _))
      have hint_v : Integrable (fun x => v * φ x) (σ : Measure X) :=
        (φ.integrable (μ := (σ : Measure X))).const_mul v
      have hφ_eq : ∫ x, φ x * h x ∂(σ : Measure X) = v * ∫ x, φ x ∂(σ : Measure X) :=
        heq ⟨φ, φ.continuous⟩
      rw [hrew, integral_sub hint_h hint_v, integral_const_mul, hφ_eq, sub_self]
    rw [integral_sub hφ_int_p hφ_int_n] at hdiff0
    linarith
  have hμ_eq : μ₁ = μ₂ := congrArg FiniteMeasure.toMeasure hfm_eq
  have hpos_zero : ∫⁻ x in {x | 0 < g x}, ENNReal.ofReal (gpos x) ∂(σ : Measure X) = 0 := by
    have hs : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const hg_meas
    have h1 := congrArg (fun m : Measure X => m {x | 0 < g x}) hμ_eq
    rw [withDensity_apply _ hs, withDensity_apply _ hs] at h1
    rw [h1]
    have h0 : ∀ x ∈ {x | 0 < g x}, ENNReal.ofReal (gneg x) = 0 := fun x hx => by
      dsimp only [gneg]; rw [max_eq_left (by linarith [Set.mem_ofPred.mp hx]), ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hs h0]; simp
  have hneg_zero : ∫⁻ x in {x | g x < 0}, ENNReal.ofReal (gneg x) ∂(σ : Measure X) = 0 := by
    have hs : MeasurableSet {x | g x < 0} := measurableSet_lt hg_meas measurable_const
    have h1 := congrArg (fun m : Measure X => m {x | g x < 0}) hμ_eq
    rw [withDensity_apply _ hs, withDensity_apply _ hs] at h1
    rw [← h1]
    have h0 : ∀ x ∈ {x | g x < 0}, ENNReal.ofReal (gpos x) = 0 := fun x hx => by
      dsimp only [gpos]; rw [max_eq_left (by linarith [Set.mem_ofPred.mp hx]), ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hs h0]; simp
  have hae_le : ∀ᵐ x ∂(σ : Measure X), g x ≤ 0 := by
    have hs : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const hg_meas
    have h : ∀ᵐ x ∂((σ : Measure X).restrict {x | 0 < g x}), ENNReal.ofReal (gpos x) = 0 :=
      (lintegral_eq_zero_iff hgpos_meas.ennreal_ofReal).mp hpos_zero
    rw [ae_restrict_iff' hs] at h
    filter_upwards [h] with x hx
    by_contra hlt; push Not at hlt
    have h0 := hx hlt
    dsimp only [gpos] at h0
    rw [max_eq_right hlt.le, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hae_ge : ∀ᵐ x ∂(σ : Measure X), 0 ≤ g x := by
    have hs : MeasurableSet {x | g x < 0} := measurableSet_lt hg_meas measurable_const
    have h : ∀ᵐ x ∂((σ : Measure X).restrict {x | g x < 0}), ENNReal.ofReal (gneg x) = 0 :=
      (lintegral_eq_zero_iff hgneg_meas.ennreal_ofReal).mp hneg_zero
    rw [ae_restrict_iff' hs] at h
    filter_upwards [h] with x hx
    by_contra hlt; push Not at hlt
    have h0 := hx hlt
    dsimp only [gneg] at h0
    rw [max_eq_right (by linarith), ENNReal.ofReal_eq_zero] at h0
    linarith
  filter_upwards [hae_le, hae_ge] with x h1 h2
  dsimp only [g] at h1 h2; linarith

/-! ### Section 2.5: Strictly Convex Penalty-Limit Borel Measurable Equivariant Selectors -/

private def sqNorm {m : ℕ} (u : Fin m → ℝ) : ℝ := ∑ j : Fin m, (u j) ^ 2

private lemma continuous_sqNorm {m : ℕ} : Continuous (sqNorm (m := m)) := by
  unfold sqNorm; fun_prop

private lemma sqNorm_perm {m : ℕ} (π : Equiv.Perm (Fin m)) (u : Fin m → ℝ) :
    sqNorm (u ∘ π) = sqNorm u :=
  Equiv.sum_comp π (fun j => (u j) ^ 2)

private def penaltyObj {m : ℕ} (i : Fin m) (k : ℕ) (u : Fin m → ℝ) : ℝ :=
  (k : ℝ) * u i + sqNorm u

private lemma continuous_penaltyObj {m : ℕ} (i : Fin m) (k : ℕ) :
    Continuous (penaltyObj i k) :=
  (continuous_const.mul (continuous_apply i)).add continuous_sqNorm

private lemma penaltyObj_nonneg_of_mem_box {M : Market} (i : Fin M.m) (k : ℕ)
    {u : Fin M.m → ℝ} (hu : u ∈ payoffBox M) : 0 ≤ penaltyObj i k u := by
  unfold penaltyObj sqNorm
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg k) (hu i (Set.mem_univ i)).1)
    (Finset.sum_nonneg fun j _ => sq_nonneg (u j))

private lemma penaltyObj_strict_midpoint {m : ℕ} (i : Fin m) (k : ℕ) {u v : Fin m → ℝ} (hne : u ≠ v) :
    penaltyObj i k ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) < (penaltyObj i k u + penaltyObj i k v) / 2 := by
  have hex : ∃ j₀ : Fin m, u j₀ ≠ v j₀ := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hsq_pos : 0 < ∑ j : Fin m, (u j - v j) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)⟩
  have hid : (penaltyObj i k u + penaltyObj i k v) / 2 -
      penaltyObj i k ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (1 / 4 : ℝ) * ∑ j : Fin m, (u j - v j) ^ 2 := by
    unfold penaltyObj sqNorm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    have hsum : (∑ j : Fin m, u j ^ 2 + ∑ j : Fin m, v j ^ 2) / 2 -
        ∑ j : Fin m, (1 / 2 * u j + 1 / 2 * v j) ^ 2 =
        ∑ j : Fin m, (1 / 4) * (u j - v j) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    linarith
  linarith

/-- Unique minimizer of `penaltyObj i k` on any nonempty compact convex set `S ⊆ Fin m → ℝ`. -/
private lemma existsUnique_min_penaltyObj {m : ℕ} (i : Fin m) (k : ℕ)
    {S : Set (Fin m → ℝ)} (hSne : S.Nonempty) (hSc : IsCompact S) (hSconv : Convex ℝ S) :
    ∃! u₀, u₀ ∈ S ∧ ∀ u ∈ S, penaltyObj i k u₀ ≤ penaltyObj i k u := by
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hSc.exists_isMinOn hSne (continuous_penaltyObj i k).continuousOn
  refine ⟨u₀, ⟨hu₀_mem, fun u hu => hu₀_min hu⟩, fun v ⟨hv_mem, hv_min⟩ => ?_⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • v ∈ S :=
    hSconv hu₀_mem hv_mem (by norm_num) (by norm_num) (by norm_num)
  have h1 : penaltyObj i k u₀ ≤ penaltyObj i k ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • v) := hu₀_min hmid_mem
  have h2 : penaltyObj i k v ≤ penaltyObj i k u₀ := hv_min u₀ hu₀_mem
  have h3 : penaltyObj i k u₀ ≤ penaltyObj i k v := hu₀_min hv_mem
  have hstrict := penaltyObj_strict_midpoint i k (Ne.symm hne)
  linarith

/-- Strictly convex penalty selector `s_{i,k}(μ) := argmin_{u ∈ R(μ)} (k u_i + ‖u‖²)`. -/
private noncomputable def szPenaltySel (M : Market) (K : ℕ) (i : Fin M.m) (k : ℕ)
    (μ : Fin M.m → KPoolParam K) : Fin M.m → ℝ :=
  (existsUnique_min_penaltyObj i k (srPayoffConv_nonempty M K μ)
    (srPayoffConv_compact M K μ) (srPayoffConv_convex M K μ)).choose

private lemma szPenaltySel_spec (M : Market) (K : ℕ) (i : Fin M.m) (k : ℕ)
    (μ : Fin M.m → KPoolParam K) :
    szPenaltySel M K i k μ ∈ srPayoffConv M K μ ∧
    ∀ u ∈ srPayoffConv M K μ, penaltyObj i k (szPenaltySel M K i k μ) ≤ penaltyObj i k u :=
  (existsUnique_min_penaltyObj i k (srPayoffConv_nonempty M K μ)
    (srPayoffConv_compact M K μ) (srPayoffConv_convex M K μ)).choose_spec.1

private lemma szPenaltySel_unique (M : Market) (K : ℕ) (i : Fin M.m) (k : ℕ)
    (μ : Fin M.m → KPoolParam K) {v : Fin M.m → ℝ}
    (hv_mem : v ∈ srPayoffConv M K μ)
    (hv_min : ∀ u ∈ srPayoffConv M K μ, penaltyObj i k v ≤ penaltyObj i k u) :
    v = szPenaltySel M K i k μ :=
  (existsUnique_min_penaltyObj i k (srPayoffConv_nonempty M K μ)
    (srPayoffConv_compact M K μ) (srPayoffConv_convex M K μ)).choose_spec.2 v ⟨hv_mem, hv_min⟩

/-- Borel measurability of `szPenaltySel M K i k` via closed sublevel sets of the constrained value function. -/
private lemma szPenaltySel_measurable (M : Market) (K : ℕ) (i : Fin M.m) (k : ℕ) :
    Measurable (szPenaltySel M K i k) := by
  -- Every closed `C ⊆ Fin M.m → ℝ` has Borel preimage `(szPenaltySel M K i k) ⁻¹' C`
  have hpre_closed : ∀ C : Set (Fin M.m → ℝ), IsClosed C →
      MeasurableSet (szPenaltySel M K i k ⁻¹' C) := by
    intro C hC
    let gVal : Set (Fin M.m → ℝ) → (Fin M.m → KPoolParam K) → ℝ≥0∞ := fun D μ =>
      ⨅ u ∈ srPayoffConv M K μ ∩ D, ENNReal.ofReal (penaltyObj i k u)
    have hgVal_meas : ∀ D : Set (Fin M.m → ℝ), IsClosed D → Measurable (gVal D) := by
      intro D hD
      refine measurable_of_Iic fun t => ?_
      -- Show `{μ | gVal D μ ≤ t}` is closed (hence Borel measurable)!
      by_cases ht : t = ⊤
      · subst ht; simp
      · have hset_eq : {μ | gVal D μ ≤ t} = Prod.fst ''
            ({p : (Fin M.m → KPoolParam K) × (Fin M.m → ℝ) |
              p.2 ∈ srPayoffConv M K p.1} ∩
             (Set.univ ×ˢ (D ∩ {u | ENNReal.ofReal (penaltyObj i k u) ≤ t}))) := by
          ext μ; simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and]
          constructor
          · intro hle
            by_cases hne : (srPayoffConv M K μ ∩ D).Nonempty
            · have hcomp : IsCompact (srPayoffConv M K μ ∩ D) := (srPayoffConv_compact M K μ).inter_right hD
              obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_penaltyObj i k).continuousOn
              have hge : ENNReal.ofReal (penaltyObj i k u₀) ≤ gVal D μ :=
                le_iInf₂ fun u hu => ENNReal.ofReal_le_ofReal (hmin hu)
              exact ⟨(μ, u₀), ⟨hu₀.1, hu₀.2, hge.trans hle⟩, rfl⟩
            · exfalso
              rw [Set.not_nonempty_iff_eq_empty] at hne
              have htop : gVal D μ = ⊤ := by
                dsimp only [gVal]; rw [hne]; simp
              rw [htop, top_le_iff] at hle
              exact ht hle
          · rintro ⟨⟨μ', u⟩, ⟨huR, huD, hule⟩, hμeq⟩
            dsimp only at hμeq; subst hμeq
            exact (iInf₂_le u ⟨huR, huD⟩).trans hule
        change MeasurableSet {μ | gVal D μ ≤ t}
        rw [hset_eq]
        have hgr_comp : IsCompact {p : (Fin M.m → KPoolParam K) × (Fin M.m → ℝ) |
            p.2 ∈ srPayoffConv M K p.1} :=
          (isCompact_univ.prod (isCompact_payoffBox M)).of_isClosed_subset
            (srPayoffConv_isClosed_graph M K) (fun p hp => ⟨Set.mem_univ _, srPayoffConv_subset_payoffBox M K p.1 hp⟩)
        have hright_closed : IsClosed ((Set.univ : Set (Fin M.m → KPoolParam K)) ×ˢ
            (D ∩ {u | ENNReal.ofReal (penaltyObj i k u) ≤ t})) :=
          isClosed_univ.prod (hD.inter (isClosed_le (ENNReal.continuous_ofReal.comp (continuous_penaltyObj i k)) continuous_const))
        exact ((hgr_comp.inter_right hright_closed).image continuous_fst).isClosed.measurableSet
    have hpre_eq : szPenaltySel M K i k ⁻¹' C = {μ | gVal C μ ≤ gVal Set.univ μ} := by
      ext μ; simp only [mem_preimage, mem_ofPred_eq]
      have hspec := szPenaltySel_spec M K i k μ
      have huniv_eq : gVal Set.univ μ = ENNReal.ofReal (penaltyObj i k (szPenaltySel M K i k μ)) := by
        apply le_antisymm
        · exact iInf₂_le (szPenaltySel M K i k μ) ⟨hspec.1, Set.mem_univ _⟩
        · exact le_iInf₂ fun u hu => ENNReal.ofReal_le_ofReal (hspec.2 u hu.1)
      rw [huniv_eq]
      constructor
      · intro hCmem
        exact iInf₂_le (szPenaltySel M K i k μ) ⟨hspec.1, hCmem⟩
      · intro hle
        by_cases hne : (srPayoffConv M K μ ∩ C).Nonempty
        · have hcomp : IsCompact (srPayoffConv M K μ ∩ C) := (srPayoffConv_compact M K μ).inter_right hC
          obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne (continuous_penaltyObj i k).continuousOn
          have hge : ENNReal.ofReal (penaltyObj i k u₀) ≤ gVal C μ :=
            le_iInf₂ fun u hu => ENNReal.ofReal_le_ofReal (hmin hu)
          have hle' : ENNReal.ofReal (penaltyObj i k u₀) ≤ ENNReal.ofReal (penaltyObj i k (szPenaltySel M K i k μ)) :=
            hge.trans hle
          have hnn_s := penaltyObj_nonneg_of_mem_box i k (srPayoffConv_subset_payoffBox M K μ hspec.1)
          have hle_real : penaltyObj i k u₀ ≤ penaltyObj i k (szPenaltySel M K i k μ) :=
            (ENNReal.ofReal_le_ofReal_iff hnn_s).mp hle'
          have heq_u₀ : u₀ = szPenaltySel M K i k μ :=
            szPenaltySel_unique M K i k μ hu₀.1 (fun u hu => hle_real.trans (hspec.2 u hu))
          rw [← heq_u₀]; exact hu₀.2
        · exfalso
          rw [Set.not_nonempty_iff_eq_empty] at hne
          have htop : gVal C μ = ⊤ := by dsimp only [gVal]; rw [hne]; simp
          rw [htop, top_le_iff] at hle
          exact ENNReal.ofReal_ne_top hle
    rw [hpre_eq]
    exact measurableSet_le (hgVal_meas C hC) (hgVal_meas Set.univ isClosed_univ)
  -- Borel σ-algebra on `Fin M.m → ℝ` is generated by open sets (equivalently closed sets)
  intro s hs
  rw [BorelSpace.measurable_eq (α := Fin M.m → ℝ)] at hs
  induction hs with
  | basic t ht =>
    have hcompl : MeasurableSet (szPenaltySel M K i k ⁻¹' tᶜ) := hpre_closed tᶜ ht.isClosed_compl
    simpa using hcompl.compl
  | empty => simp
  | compl t _ ih => exact ih.compl
  | iUnion f _ ih => rw [Set.preimage_iUnion]; exact MeasurableSet.iUnion ih

/-- Minimum coordinate `m_i(μ) = min_{u ∈ R(μ)} u_i`. -/
private noncomputable def szMinCoord (M : Market) (K : ℕ) (i : Fin M.m)
    (μ : Fin M.m → KPoolParam K) : ℝ :=
  ((srPayoffConv_compact M K μ).exists_isMinOn (srPayoffConv_nonempty M K μ)
    (continuous_apply i).continuousOn).choose i

private lemma szMinCoord_spec (M : Market) (K : ℕ) (i : Fin M.m) (μ : Fin M.m → KPoolParam K) :
    (∃ u ∈ srPayoffConv M K μ, u i = szMinCoord M K i μ) ∧
    (∀ u ∈ srPayoffConv M K μ, szMinCoord M K i μ ≤ u i) := by
  have h := ((srPayoffConv_compact M K μ).exists_isMinOn (srPayoffConv_nonempty M K μ)
    (continuous_apply i).continuousOn).choose_spec
  exact ⟨⟨_, h.1, rfl⟩, fun u hu => h.2 hu⟩

private lemma szMinCoord_perm (M : Market) (K : ℕ) (π : Equiv.Perm (Fin M.m))
    (i : Fin M.m) (μ : Fin M.m → KPoolParam K) :
    szMinCoord M K i (μ ∘ π) = szMinCoord M K (π i) μ := by
  obtain ⟨⟨u₁, hu₁, heq₁⟩, hmin₁⟩ := szMinCoord_spec M K i (μ ∘ π)
  obtain ⟨⟨u₂, hu₂, heq₂⟩, hmin₂⟩ := szMinCoord_spec M K (π i) μ
  apply le_antisymm
  · have h2 : (u₂ ∘ π) ∈ srPayoffConv M K (μ ∘ π) := (srPayoffConv_equivariant M K π μ u₂).mp hu₂
    have := hmin₁ (u₂ ∘ π) h2
    simpa [heq₂] using this
  · have h1 : (u₁ ∘ π.symm) ∈ srPayoffConv M K μ := by
      refine (srPayoffConv_equivariant M K π μ (u₁ ∘ π.symm)).mpr ?_
      have : (u₁ ∘ π.symm) ∘ π = u₁ := by ext j : 1; simp
      rwa [this]
    have := hmin₂ (u₁ ∘ π.symm) h1
    simpa [heq₁] using this

/-- Minimum-norm `S_m`-equivariant Borel measurable selector `s_0(μ) = argmin_{u ∈ R(μ)} ‖u‖²`. -/
private noncomputable def szMinNormSel (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) : Fin M.m → ℝ :=
  szPenaltySel M K 0 0 μ

private lemma szMinNormSel_mem (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    szMinNormSel M K μ ∈ srPayoffConv M K μ :=
  (szPenaltySel_spec M K 0 0 μ).1

private lemma szMinNormSel_measurable (M : Market) (K : ℕ) :
    Measurable (szMinNormSel M K) :=
  szPenaltySel_measurable M K 0 0

private lemma szMinNormSel_equivariant (M : Market) (K : ℕ)
    (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K) :
    szMinNormSel M K (μ ∘ π) = (szMinNormSel M K μ) ∘ π := by
  have hspec := szPenaltySel_spec M K 0 0 μ
  symm
  refine szPenaltySel_unique M K 0 0 (μ ∘ π) ((srPayoffConv_equivariant M K π μ _).mp hspec.1) ?_
  intro u hu
  have hu' : (u ∘ π.symm) ∈ srPayoffConv M K μ := by
    refine (srPayoffConv_equivariant M K π μ (u ∘ π.symm)).mpr ?_
    have : (u ∘ π.symm) ∘ π = u := by ext j : 1; simp
    rwa [this]
  have hle := hspec.2 (u ∘ π.symm) hu'
  simp only [penaltyObj, Nat.cast_zero, zero_mul, zero_add] at hle ⊢
  rw [sqNorm_perm π, ← sqNorm_perm π.symm u]
  exact hle

private def szPunishSlice (M : Market) (K : ℕ) (i : Fin M.m)
    (μ : Fin M.m → KPoolParam K) : Set (Fin M.m → ℝ) :=
  srPayoffConv M K μ ∩ {u | u i = szMinCoord M K i μ}

private lemma szPunishSlice_nonempty (M : Market) (K : ℕ) (i : Fin M.m)
    (μ : Fin M.m → KPoolParam K) : (szPunishSlice M K i μ).Nonempty := by
  obtain ⟨⟨u, hu, heq⟩, _⟩ := szMinCoord_spec M K i μ
  exact ⟨u, hu, heq⟩

private lemma szPunishSlice_compact (M : Market) (K : ℕ) (i : Fin M.m)
    (μ : Fin M.m → KPoolParam K) : IsCompact (szPunishSlice M K i μ) :=
  (srPayoffConv_compact M K μ).inter_right (isClosed_eq (continuous_apply i) continuous_const)

private lemma szPunishSlice_convex (M : Market) (K : ℕ) (i : Fin M.m)
    (μ : Fin M.m → KPoolParam K) : Convex ℝ (szPunishSlice M K i μ) :=
  (srPayoffConv_convex M K μ).inter fun u hu v hv a b _ _ hab => by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    rw [hu, hv, ← add_mul, hab, one_mul]

/-- Punishing selector `s_i(μ) = argmin {‖u‖² : u ∈ R(μ), u_i = m_i(μ)}`. -/
private noncomputable def szPunishSel (M : Market) (K : ℕ) (i : Fin M.m)
    (μ : Fin M.m → KPoolParam K) : Fin M.m → ℝ :=
  (existsUnique_min_penaltyObj (0 : Fin M.m) 0
    (szPunishSlice_nonempty M K i μ) (szPunishSlice_compact M K i μ) (szPunishSlice_convex M K i μ)).choose

private lemma szPunishSel_spec (M : Market) (K : ℕ) (i : Fin M.m) (μ : Fin M.m → KPoolParam K) :
    szPunishSel M K i μ ∈ srPayoffConv M K μ ∧
    szPunishSel M K i μ i = szMinCoord M K i μ ∧
    ∀ u ∈ srPayoffConv M K μ, u i = szMinCoord M K i μ →
      sqNorm (szPunishSel M K i μ) ≤ sqNorm u := by
  dsimp only [szPunishSel]
  have h := (existsUnique_min_penaltyObj (0 : Fin M.m) 0
    (szPunishSlice_nonempty M K i μ) (szPunishSlice_compact M K i μ) (szPunishSlice_convex M K i μ)).choose_spec.1
  refine ⟨h.1.1, h.1.2, fun u hu hui => ?_⟩
  have hle := h.2 u ⟨hu, hui⟩
  simpa [penaltyObj] using hle

private lemma szPunishSel_unique (M : Market) (K : ℕ) (i : Fin M.m) (μ : Fin M.m → KPoolParam K)
    {v : Fin M.m → ℝ} (hv_mem : v ∈ srPayoffConv M K μ) (hvi : v i = szMinCoord M K i μ)
    (hv_min : ∀ u ∈ srPayoffConv M K μ, u i = szMinCoord M K i μ → sqNorm v ≤ sqNorm u) :
    v = szPunishSel M K i μ := by
  dsimp only [szPunishSel]
  refine (existsUnique_min_penaltyObj (0 : Fin M.m) 0
    (szPunishSlice_nonempty M K i μ) (szPunishSlice_compact M K i μ) (szPunishSlice_convex M K i μ)).choose_spec.2
    v ⟨⟨hv_mem, hvi⟩, fun u hu => ?_⟩
  simpa [penaltyObj] using hv_min u hu.1 hu.2

/-- Pointwise limit `s_{i,k}(μ) → s_i(μ)` as `k → ∞`! -/
private lemma szPenaltySel_tendsto_punish (M : Market) (K : ℕ) (i : Fin M.m)
    (μ : Fin M.m → KPoolParam K) :
    Tendsto (fun k => szPenaltySel M K i k μ) atTop (𝓝 (szPunishSel M K i μ)) := by
  set s := szPunishSel M K i μ
  have hs := szPunishSel_spec M K i μ
  have hsi : s i = szMinCoord M K i μ := hs.2.1
  have hmin := (szMinCoord_spec M K i μ).2
  have hnorm_le : ∀ k : ℕ, sqNorm (szPenaltySel M K i k μ) ≤ sqNorm s := fun k => by
    have hk := (szPenaltySel_spec M K i k μ).2 s hs.1
    have hge : szMinCoord M K i μ ≤ szPenaltySel M K i k μ i := hmin _ (szPenaltySel_spec M K i k μ).1
    unfold penaltyObj at hk
    rw [hsi] at hk
    have hkm : (k : ℝ) * szMinCoord M K i μ ≤ (k : ℝ) * szPenaltySel M K i k μ i :=
      mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg k)
    linarith
  have hcoord_lim : Tendsto (fun k => szPenaltySel M K i k μ i) atTop (𝓝 (szMinCoord M K i μ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by
        have h : Tendsto (fun k : ℕ => szMinCoord M K i μ + sqNorm s / (k : ℝ)) atTop
            (𝓝 (szMinCoord M K i μ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        simpa using h)
      (Eventually.of_forall fun k => hmin _ (szPenaltySel_spec M K i k μ).1) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hle := (szPenaltySel_spec M K i k μ).2 s hs.1
    unfold penaltyObj at hle
    rw [hsi] at hle
    have hsq_nn : 0 ≤ sqNorm (szPenaltySel M K i k μ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← sub_le_iff_le_add', le_div_iff₀ hkpos]
    nlinarith
  -- Compactness + uniqueness of minimizer forces full convergence `s_{i,k}(μ) → s`
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hnext : ∀ N : ℕ, ∃ k ≥ N, ε ≤ dist (szPenaltySel M K i k μ) s := fun N => hfreq N
  let φ : ℕ → ℕ := Nat.rec (hnext 0).choose (fun _ prev => (hnext (prev + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun r =>
    Nat.lt_of_succ_le (hnext (φ r + 1)).choose_spec.1
  have hφ_far : ∀ r, ε ≤ dist (szPenaltySel M K i (φ r) μ) s := fun r => by
    cases r with
    | zero => exact (hnext 0).choose_spec.2
    | succ r => exact (hnext (φ r + 1)).choose_spec.2
  obtain ⟨u₀, hu₀_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (srPayoffConv_compact M K μ).isSeqCompact (fun r => (szPenaltySel_spec M K i (φ r) μ).1)
  have hu₀_i : u₀ i = szMinCoord M K i μ :=
    tendsto_nhds_unique (((continuous_apply i).tendsto u₀).comp hψ_lim)
      (hcoord_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop))
  have hu₀_norm : sqNorm u₀ ≤ sqNorm s :=
    le_of_tendsto ((continuous_sqNorm.tendsto u₀).comp hψ_lim)
      (Eventually.of_forall fun r => hnorm_le (φ (ψ r)))
  have hu₀_eq : u₀ = s :=
    szPunishSel_unique M K i μ hu₀_mem hu₀_i (fun u hu hui => hu₀_norm.trans (hs.2.2 u hu hui))
  have hdist0 : Tendsto (fun r => dist (szPenaltySel M K i (φ (ψ r)) μ) s) atTop (𝓝 0) := by
    rw [← hu₀_eq]; exact tendsto_iff_dist_tendsto_zero.mp hψ_lim
  have hle0 : ε ≤ 0 := ge_of_tendsto hdist0 (Eventually.of_forall fun r => hφ_far (ψ r))
  linarith

private lemma szPunishSel_measurable (M : Market) (K : ℕ) (i : Fin M.m) :
    Measurable (szPunishSel M K i) :=
  measurable_of_tendsto_metrizable (fun k => szPenaltySel_measurable M K i k)
    (tendsto_pi_nhds.mpr fun μ => szPenaltySel_tendsto_punish M K i μ)

private lemma szPunishSel_equivariant (M : Market) (K : ℕ)
    (π : Equiv.Perm (Fin M.m)) (i : Fin M.m) (μ : Fin M.m → KPoolParam K) :
    szPunishSel M K i (μ ∘ π) = (szPunishSel M K (π i) μ) ∘ π := by
  have hspec := szPunishSel_spec M K (π i) μ
  symm
  refine szPunishSel_unique M K i (μ ∘ π) ((srPayoffConv_equivariant M K π μ _).mp hspec.1)
    (by simp [hspec.2.1, szMinCoord_perm]) ?_
  intro u hu hui
  have hu' : (u ∘ π.symm) ∈ srPayoffConv M K μ := by
    refine (srPayoffConv_equivariant M K π μ (u ∘ π.symm)).mpr ?_
    have : (u ∘ π.symm) ∘ π = u := by ext j : 1; simp
    rwa [this]
  have hui' : (u ∘ π.symm) (π i) = szMinCoord M K (π i) μ := by
    simpa [szMinCoord_perm] using hui
  rw [sqNorm_perm π, ← sqNorm_perm π.symm u]
  exact hspec.2.2 (u ∘ π.symm) hu' hui'

/-! ### Section 2.6: Dense Grid on `KPoolParam K` and Main Simon–Zame Existence Theorem -/

/-- Dimension of the `k`-th dense grid on `KPoolParam K`. -/
private def kPoolGridDim (K k : ℕ) : ℕ := (k + 2) ^ (2 * K + 1) - 1

private lemma kPoolGridDim_succ (K k : ℕ) : kPoolGridDim K k + 1 = (k + 2) ^ (2 * K + 1) := by
  unfold kPoolGridDim
  have hpos : 1 ≤ (k + 2) ^ (2 * K + 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Running-maximum clamping map from raw grid tuples into `KPoolParam K`. -/
private noncomputable def kPoolGridClamp (K k : ℕ)
    (g : Fin (2 * K + 1) → Fin (k + 2)) : KPoolParam K :=
  let N : ℕ := k + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let c : Fin (2 * K + 1) → ℕ := fun t =>
    (Finset.univ.filter fun s : Fin (2 * K + 1) => s ≤ t).sup (fun s => (g s).val)
  have hc_mono : Monotone c := fun t₁ t₂ ht =>
    Finset.sup_mono fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.trans ht⟩
  have hc_le : ∀ t, c t ≤ N := fun t => Finset.sup_le fun s _ => Nat.lt_succ_iff.mp (g s).isLt
  ⟨((c 0 : ℝ) / (N : ℝ), fun i : Fin K =>
      ((c ⟨2 * i.val + 1, by omega⟩ : ℝ) / (N : ℝ),
       (c ⟨2 * i.val + 2, by omega⟩ : ℝ) / (N : ℝ))),
    div_nonneg (Nat.cast_nonneg _) hNpos.le,
    (div_le_one hNpos).mpr (by exact_mod_cast hc_le 0),
    fun i => ⟨
      div_le_div_of_nonneg_right (by exact_mod_cast hc_mono (Fin.zero_le _)) hNpos.le,
      div_le_div_of_nonneg_right (by
        have hle : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * K + 1)) ≤ (⟨2 * i.val + 2, by omega⟩ : Fin (2 * K + 1)) := by
          change 2 * i.val + 1 ≤ 2 * i.val + 2; omega
        exact_mod_cast hc_mono hle) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast hc_le ⟨2 * i.val + 2, by omega⟩)⟩,
    fun i j hij =>
      div_le_div_of_nonneg_right (by
        have hle : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * K + 1)) ≤ (⟨2 * j.val + 1, by omega⟩ : Fin (2 * K + 1)) := by
          change 2 * i.val + 2 ≤ 2 * j.val + 1; have : i.val < j.val := hij; omega
        exact_mod_cast hc_mono hle) hNpos.le⟩

/-- Enumerated dense finite grid `kPoolGrid K k : Fin (kPoolGridDim K k + 1) → KPoolParam K`. -/
private noncomputable def kPoolGrid (K k : ℕ) : Fin (kPoolGridDim K k + 1) → KPoolParam K :=
  let e : Fin (kPoolGridDim K k + 1) ≃ (Fin (2 * K + 1) → Fin (k + 2)) :=
    (finCongr (kPoolGridDim_succ K k)).trans
      ((Fintype.equivFinOfCardEq (by simp)).symm)
  fun idx => kPoolGridClamp K k (e idx)

private lemma kPoolGrid_dense (K k : ℕ) (p : KPoolParam K) :
    ∃ idx : Fin (kPoolGridDim K k + 1), dist (kPoolGrid K k idx) p ≤ 1 / ((k : ℝ) + 1) := by
  set N : ℕ := k + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let coord : Fin (2 * K + 1) → ℝ := fun t =>
    if h0 : t.val = 0 then p.r
    else if t.val % 2 = 1 then p.α ⟨(t.val - 1) / 2, by omega⟩
    else p.β ⟨(t.val - 2) / 2, by omega⟩
  have hcoord_mono : Monotone coord := by
    intro s t hst
    have hval : s.val ≤ t.val := hst
    unfold coord
    split_ifs with hs0 hs1 ht0 ht1 ht0' ht1'
    · exact le_rfl
    · exact p.hrα _
    · exact (p.hrα _).trans (p.hαβ _)
    · omega
    · rcases eq_or_lt_of_le (show (s.val - 1) / 2 ≤ (t.val - 1) / 2 by omega) with heq | hlt
      · have hfin : (⟨(s.val - 1) / 2, by omega⟩ : Fin K) = ⟨(t.val - 1) / 2, by omega⟩ := Fin.ext heq
        rw [hfin]
      · exact (p.hαβ _).trans (p.hdisj (show (⟨(s.val - 1) / 2, by omega⟩ : Fin K) < ⟨(t.val - 1) / 2, by omega⟩ from hlt))
    · rcases eq_or_lt_of_le (show (s.val - 1) / 2 ≤ (t.val - 2) / 2 by omega) with heq | hlt
      · have hfin : (⟨(s.val - 1) / 2, by omega⟩ : Fin K) = ⟨(t.val - 2) / 2, by omega⟩ := Fin.ext heq
        rw [hfin]; exact p.hαβ _
      · exact (p.hαβ _).trans ((p.hdisj (show (⟨(s.val - 1) / 2, by omega⟩ : Fin K) < ⟨(t.val - 2) / 2, by omega⟩ from hlt)).trans (p.hαβ _))
    · omega
    · exact p.hdisj (show (⟨(s.val - 2) / 2, by omega⟩ : Fin K) < ⟨(t.val - 1) / 2, by omega⟩ by change (s.val - 2) / 2 < (t.val - 1) / 2; omega)
    · rcases eq_or_lt_of_le (show (s.val - 2) / 2 ≤ (t.val - 2) / 2 by omega) with heq | hlt
      · have hfin : (⟨(s.val - 2) / 2, by omega⟩ : Fin K) = ⟨(t.val - 2) / 2, by omega⟩ := Fin.ext heq
        rw [hfin]
      · exact (p.hdisj (show (⟨(s.val - 2) / 2, by omega⟩ : Fin K) < ⟨(t.val - 2) / 2, by omega⟩ from hlt)).trans (p.hαβ _)
  let g : Fin (2 * K + 1) → Fin (k + 2) := fun t =>
    ⟨min N ⌊coord t * (N : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hg_mono : Monotone (fun t => (g t).val) := fun s t hst =>
    min_le_min_left N (Nat.floor_mono (mul_le_mul_of_nonneg_right (hcoord_mono hst) hNpos.le))
  let e : Fin (kPoolGridDim K k + 1) ≃ (Fin (2 * K + 1) → Fin (k + 2)) :=
    (finCongr (kPoolGridDim_succ K k)).trans ((Fintype.equivFinOfCardEq (by simp)).symm)
  refine ⟨e.symm g, ?_⟩
  have hclamp : kPoolGrid K k (e.symm g) = kPoolGridClamp K k g := by simp [kPoolGrid, e]
  rw [hclamp]
  have hsup_eq : ∀ t : Fin (2 * K + 1),
      (Finset.univ.filter fun s : Fin (2 * K + 1) => s ≤ t).sup (fun s => (g s).val) = (g t).val := fun t => by
    apply le_antisymm
    · exact Finset.sup_le fun s hs => hg_mono (Finset.mem_filter.mp hs).2
    · exact Finset.le_sup (f := fun s => (g s).val) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  have hround : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → |((min N ⌊x * (N : ℝ)⌋₊ : ℕ) : ℝ) / (N : ℝ) - x| ≤ 1 / (N : ℝ) := by
    intro x hx0 hx1
    have hmul_nn : 0 ≤ x * (N : ℝ) := mul_nonneg hx0 hNpos.le
    have hmul_le : x * (N : ℝ) ≤ (N : ℝ) := by nlinarith
    have hfl_le : (⌊x * (N : ℝ)⌋₊ : ℝ) ≤ x * (N : ℝ) := Nat.floor_le hmul_nn
    have hfl_le_N : ⌊x * (N : ℝ)⌋₊ ≤ N := by exact_mod_cast hfl_le.trans hmul_le
    rw [min_eq_right hfl_le_N]
    have hlt_succ : x * (N : ℝ) < (⌊x * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have h1 : (⌊x * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) - x + 1 / (N : ℝ) =
          ((⌊x * (N : ℝ)⌋₊ : ℝ) + 1 - x * (N : ℝ)) / (N : ℝ) := by field_simp [hNpos.ne']; ring
      have h2 : 0 ≤ ((⌊x * (N : ℝ)⌋₊ : ℝ) + 1 - x * (N : ℝ)) / (N : ℝ) := div_nonneg (by linarith) hNpos.le
      linarith
    · have : (⌊x * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) - x ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hNpos]; exact hfl_le
      linarith [div_pos zero_lt_one hNpos]
  have hcast : ((k : ℝ) + 1) = (N : ℝ) := by simp [N]
  rw [hcast]
  change max (dist ((kPoolGridClamp K k g).r) p.r)
    (dist (fun i : Fin K => ((kPoolGridClamp K k g).α i, (kPoolGridClamp K k g).β i))
          (fun i : Fin K => (p.α i, p.β i))) ≤ 1 / (N : ℝ)
  apply max_le
  · dsimp only [kPoolGridClamp, KPoolParam.r]
    rw [hsup_eq 0, Real.dist_eq]
    have hc0 : coord 0 = p.r := by simp [coord]
    have hr := hround p.hr0 p.hr1
    dsimp only [KPoolParam.r] at hc0 hr
    rw [show (g 0).val = min N ⌊coord 0 * (N : ℝ)⌋₊ from rfl, hc0]
    exact hr
  · rw [dist_pi_le_iff (div_nonneg zero_le_one hNpos.le)]
    intro i
    change max (dist ((kPoolGridClamp K k g).α i) (p.α i)) (dist ((kPoolGridClamp K k g).β i) (p.β i)) ≤ 1 / (N : ℝ)
    apply max_le
    · dsimp only [kPoolGridClamp, KPoolParam.α]
      rw [hsup_eq ⟨2 * i.val + 1, by omega⟩, Real.dist_eq]
      have hc1 : coord ⟨2 * i.val + 1, by omega⟩ = p.α i := by
        have hne : 2 * i.val + 1 ≠ 0 := by omega
        have hmod : (2 * i.val + 1) % 2 = 1 := by omega
        have hdiv : (2 * i.val + 1 - 1) / 2 = i.val := by omega
        dsimp only [coord]
        simp only [hne, hmod, ↓reduceDIte, ↓reduceIte]
        congr 1; exact Fin.ext hdiv
      have hr := hround (p.hα0 i) (p.hα1 i)
      dsimp only [KPoolParam.α] at hc1 hr
      rw [show (g ⟨2 * i.val + 1, by omega⟩).val = min N ⌊coord ⟨2 * i.val + 1, by omega⟩ * (N : ℝ)⌋₊ from rfl, hc1]
      exact hr
    · dsimp only [kPoolGridClamp, KPoolParam.β]
      rw [hsup_eq ⟨2 * i.val + 2, by omega⟩, Real.dist_eq]
      have hc2 : coord ⟨2 * i.val + 2, by omega⟩ = p.β i := by
        have hne : 2 * i.val + 2 ≠ 0 := by omega
        have hmod : (2 * i.val + 2) % 2 ≠ 1 := by omega
        have hdiv : (2 * i.val + 2 - 2) / 2 = i.val := by omega
        dsimp only [coord]
        simp only [hne, hmod, ↓reduceDIte, ↓reduceIte]
        congr 1; exact Fin.ext hdiv
      have hr := hround (p.hβ0 i) (p.hβ1 i)
      dsimp only [KPoolParam.β] at hc2 hr
      rw [show (g ⟨2 * i.val + 2, by omega⟩).val = min N ⌊coord ⟨2 * i.val + 2, by omega⟩ * (N : ℝ)⌋₊ from rfl, hc2]
      exact hr


/-! ### Section 2.7: Modular Helpers and Main Simon–Zame Existence Theorem (`prop_sz_exist`) -/

private noncomputable def szToBox (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) : Fin M.m → UnitI :=
  fun j => ⟨szMinNormSel M K μ j,
    srPayoffConv_subset_payoffBox M K μ (szMinNormSel_mem M K μ) j (Set.mem_univ j)⟩

private def szBoxToVec {m : ℕ} (u : Fin m → UnitI) : Fin m → ℝ := fun j => (u j).1

private noncomputable def szGraphMap (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) := (μ, szToBox M K μ)

private def szGrBox (M : Market) (K : ℕ) : Set ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI)) :=
  {p | szBoxToVec p.2 ∈ srPayoffConv M K p.1}

private lemma szToBox_measurable (M : Market) (K : ℕ) : Measurable (szToBox M K) :=
  measurable_pi_iff.mpr fun j =>
    ((measurable_pi_apply j).comp (szMinNormSel_measurable M K)).subtype_mk

private lemma szBoxToVec_continuous {m : ℕ} : Continuous (szBoxToVec (m := m)) :=
  continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)

private lemma szGraphMap_measurable (M : Market) (K : ℕ) : Measurable (szGraphMap M K) :=
  measurable_id.prodMk (szToBox_measurable M K)

private lemma szGrBox_isClosed (M : Market) (K : ℕ) : IsClosed (szGrBox M K) :=
  (srPayoffConv_isClosed_graph M K).preimage
    (continuous_fst.prodMk (szBoxToVec_continuous.comp continuous_snd))

/-- Product-measure integral against a symmetric finite discrete measure equals the finite product sum. -/
private lemma sz_finDiscrete_pi_integral {M : Market} {K d : ℕ}
    (G : Fin (d + 1) → KPoolParam K) {x : Fin (d + 1) → ℝ} (hx : x ∈ stdSimplex d)
    (f : (Fin M.m → KPoolParam K) → ℝ) :
    ∫ μ, f μ ∂(piProb (fun _ : Fin M.m => finDiscreteProb G hx) : Measure (Fin M.m → KPoolParam K)) =
      ∑ τ : Fin M.m → Fin (d + 1), (∏ j : Fin M.m, x (τ j)) * f (G ∘ τ) := by
  have hmeas_eq : (piProb (fun _ : Fin M.m => finDiscreteProb G hx) : Measure (Fin M.m → KPoolParam K)) =
      ∑ τ : Fin M.m → Fin (d + 1), ENNReal.ofReal (∏ j : Fin M.m, x (τ j)) • Measure.dirac (G ∘ τ) := by
    refine Measure.pi_eq fun S hS => ?_
    rw [← Measure.sum_fintype, Measure.sum_apply _ (MeasurableSet.univ_pi hS), tsum_fintype]
    have hL : ∀ j : Fin M.m, (finDiscreteProb G hx : Measure (KPoolParam K)) (S j) =
        ∑ i : Fin (d + 1), ENNReal.ofReal (x i) * (S j).indicator 1 (G i) := fun j => by
      change (∑ i : Fin (d + 1), ENNReal.ofReal (x i) • Measure.dirac (G i)) (S j) = _
      rw [← Measure.sum_fintype, Measure.sum_apply _ (hS j), tsum_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hS j)]
    simp_rw [hL, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hS),
        Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => hx.1 (τ j))]
    congr 1
    by_cases hmem : (G ∘ τ) ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      symm; apply Finset.prod_eq_one; intro j _
      have hj : G (τ j) ∈ S j := hmem j (Set.mem_univ j)
      exact Set.indicator_of_mem hj 1
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_pi, mem_univ, true_implies, Function.comp_apply, not_forall] at hmem
      obtain ⟨j₀, hj₀⟩ := hmem
      symm; apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      rw [Set.indicator_of_notMem hj₀]
  rw [hmeas_eq]
  have hint_τ : ∀ τ ∈ (Finset.univ : Finset (Fin M.m → Fin (d + 1))),
      Integrable f (ENNReal.ofReal (∏ j : Fin M.m, x (τ j)) • Measure.dirac (G ∘ τ)) := fun τ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint_τ]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => hx.1 (τ j)), smul_eq_mul]

/-- Finite-grid symmetric Nash equilibrium for `szMinNormSel M K` on an arbitrary finite grid `G`,
abstracted over `d` and `G` so `kPoolGridDim` is never unfolded during elaboration. -/
private lemma sz_grid_nash_exists_aux (M : Market) (K d : ℕ) (G : Fin (d + 1) → KPoolParam K) :
    ∃ (x : Fin (d + 1) → ℝ) (hx : x ∈ stdSimplex d),
      let σ : ProbabilityMeasure (KPoolParam K) := finDiscreteProb G hx
      let πσ : ProbabilityMeasure (Fin M.m → KPoolParam K) := piProb (fun _ : Fin M.m => σ)
      let v : ℝ := ∫ μ, szMinNormSel M K μ 0 ∂πσ.toMeasure
      (v ∈ Icc (0 : ℝ) 1) ∧
      (∀ i : Fin (d + 1),
        ∫ μ, szMinNormSel M K (Function.update μ 0 (G i)) 0 ∂πσ.toMeasure ≤ v) ∧
      (∀ φc : C(KPoolParam K, ℝ),
        ∫ p, φc (p.1 0) * (p.2 0).1 ∂(πσ.map (szGraphMap M K)).toMeasure =
          v * ∫ y, φc y ∂σ.toMeasure) := by
  let q0 := szMinNormSel M K
  let u : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x i =>
    ∑ τ : {j : Fin M.m // j ≠ 0} → Fin (d + 1),
      (∏ j : {j : Fin M.m // j ≠ 0}, x (τ j)) *
        q0 (fun k => if hk : k = 0 then G i else G (τ ⟨k, hk⟩)) 0
  have hu_cont : ContinuousOn u (stdSimplex d) := by
    have hc : Continuous u := by dsimp only [u]; fun_prop
    exact hc.continuousOn
  obtain ⟨x, hx_mem, hx_nash⟩ := nash_symmetric_mixed_eq d u hu_cont
  let σ : ProbabilityMeasure (KPoolParam K) := finDiscreteProb G hx_mem
  let πσ : ProbabilityMeasure (Fin M.m → KPoolParam K) := piProb (fun _ : Fin M.m => σ)
  let v : ℝ := ∫ μ, q0 μ 0 ∂πσ.toMeasure
  let e : Fin (d + 1) × ({j : Fin M.m // j ≠ 0} → Fin (d + 1)) ≃ (Fin M.m → Fin (d + 1)) :=
    { toFun := fun p k => if hk : k = 0 then p.1 else p.2 ⟨k, hk⟩
      invFun := fun τ => (τ 0, fun j => τ j.1)
      left_inv := fun ⟨i0, τ'⟩ => by
        ext : 1
        · simp
        · funext ⟨k, hk⟩; simp [hk]
      right_inv := fun τ => by
        funext k; by_cases hk : k = 0 <;> simp [hk] }
  have hprod_erase : ∀ (i0 : Fin (d + 1)) (τ' : {j : Fin M.m // j ≠ 0} → Fin (d + 1)),
      ∏ j ∈ Finset.univ.erase (0 : Fin M.m), x (e (i0, τ') j) =
        ∏ j : {j : Fin M.m // j ≠ 0}, x (τ' j) := fun i0 τ' => by
    let e2 : {j : Fin M.m // j ≠ 0} ≃ {j : Fin M.m // j ∈ Finset.univ.erase (0 : Fin M.m)} :=
      Equiv.subtypeEquivRight fun j => by simp
    rw [← Finset.prod_coe_sort (Finset.univ.erase (0 : Fin M.m)), ← Equiv.prod_comp e2]
    refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by simp [e, e2, hj]
  have hU_eq : ∀ i : Fin (d + 1),
      ∫ μ, q0 (Function.update μ 0 (G i)) 0 ∂πσ.toMeasure = u x i := fun i => by
    rw [sz_finDiscrete_pi_integral G hx_mem, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ i0 : Fin (d + 1),
        ∑ τ' : {j : Fin M.m // j ≠ 0} → Fin (d + 1),
          (∏ j : Fin M.m, x (e (i0, τ') j)) * q0 (Function.update (G ∘ e (i0, τ')) 0 (G i)) 0 =
        x i0 * u x i := fun i0 => by
      dsimp only [u]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin M.m)), hprod_erase i0 τ']
      have hupd : Function.update (G ∘ e (i0, τ')) 0 (G i) =
          fun k => if hk : k = 0 then G i else G (τ' ⟨k, hk⟩) := by
        funext k; by_cases hk : k = 0 <;> simp [e, hk]
      have h0 : e (i0, τ') 0 = i0 := by simp [e]
      rw [hupd, h0]; ring
    simp_rw [hinner, ← Finset.sum_mul, hx_mem.2, one_mul]
  have hv_eq : v = ∑ i : Fin (d + 1), x i * u x i := by
    dsimp only [v]
    rw [sz_finDiscrete_pi_integral G hx_mem, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i0 _ => ?_
    dsimp only [u]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin M.m)), hprod_erase i0 τ']
    have hcomp : (G ∘ e (i0, τ')) = fun k => if hk : k = 0 then G i0 else G (τ' ⟨k, hk⟩) := by
      funext k; by_cases hk : k = 0 <;> simp [e, hk]
    have h0 : e (i0, τ') 0 = i0 := by simp [e]
    rw [hcomp, h0]; ring
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := by
    have hq_box : ∀ μ, q0 μ 0 ∈ Icc (0 : ℝ) 1 := fun μ =>
      srPayoffConv_subset_payoffBox M K μ (szMinNormSel_mem M K μ) 0 (Set.mem_univ 0)
    have hint : Integrable (fun μ => q0 μ 0) πσ.toMeasure :=
      Integrable.of_bound ((measurable_pi_apply 0).comp (szMinNormSel_measurable M K)).aestronglyMeasurable 1
        (Eventually.of_forall fun μ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hq_box μ).1]; exact (hq_box μ).2)
    constructor
    · exact integral_nonneg fun μ => (hq_box μ).1
    · calc v ≤ ∫ _μ, (1 : ℝ) ∂πσ.toMeasure :=
            integral_mono hint (integrable_const 1) (fun μ => (hq_box μ).2)
        _ = 1 := by simp
  have hineq : ∀ i : Fin (d + 1), ∫ μ, q0 (Function.update μ 0 (G i)) 0 ∂πσ.toMeasure ≤ v := by
    intro i; rw [hU_eq i, hv_eq]; exact hx_nash i
  have hslack : ∀ i : Fin (d + 1), x i * u x i = x i * v := by
    have hsum0 : ∑ i : Fin (d + 1), x i * (v - u x i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx_mem.2, one_mul, ← hv_eq, sub_self]
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hx_mem.1 j) (sub_nonneg.mpr (by rw [hv_eq]; exact hx_nash j))).mp hsum0 i (Finset.mem_univ i)
    linarith [mul_sub (x i) v (u x i)]
  refine ⟨x, hx_mem, hv_mem, hineq, fun φc => ?_⟩
  have hcont_f : Continuous (fun p : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) => φc (p.1 0) * (p.2 0).1) :=
    (φc.continuous.comp ((continuous_apply 0).comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))
  have hmap : ∫ p, φc (p.1 0) * (p.2 0).1 ∂(πσ.map (szGraphMap M K)).toMeasure =
      ∫ μ, φc (μ 0) * q0 μ 0 ∂πσ.toMeasure := by
    change ∫ p, φc (p.1 0) * (p.2 0).1 ∂(Measure.map (szGraphMap M K) πσ.toMeasure) = _
    rw [integral_map (szGraphMap_measurable M K).aemeasurable hcont_f.aestronglyMeasurable]
    rfl
  rw [hmap, sz_finDiscrete_pi_integral G hx_mem, integral_finDiscreteProb G hx_mem,
      ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  have hinner : ∑ τ' : {j : Fin M.m // j ≠ 0} → Fin (d + 1),
      (∏ j : Fin M.m, x (e (i0, τ') j)) * (φc ((G ∘ e (i0, τ')) 0) * q0 (G ∘ e (i0, τ')) 0) =
      φc (G i0) * (x i0 * u x i0) := by
    dsimp only [u]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin M.m)), hprod_erase i0 τ']
    have hcomp : (G ∘ e (i0, τ')) = fun k => if hk : k = 0 then G i0 else G (τ' ⟨k, hk⟩) := by
      funext k; by_cases hk : k = 0 <;> simp [e, hk]
    have h0 : e (i0, τ') 0 = i0 := by simp [e]
    rw [hcomp]; simp only [h0, ↓reduceDIte]; ring
  rw [hinner, hslack i0]; ring

/-- Finite-grid symmetric Nash equilibrium for `szMinNormSel M K`, together with the exact
unilateral deviation inequality and complementary-slackness test-function identity. -/
private lemma sz_grid_nash_exists (M : Market) (K r : ℕ) :
    ∃ (x : Fin (kPoolGridDim K r + 1) → ℝ) (hx : x ∈ stdSimplex (kPoolGridDim K r)),
      let σ : ProbabilityMeasure (KPoolParam K) := finDiscreteProb (kPoolGrid K r) hx
      let πσ : ProbabilityMeasure (Fin M.m → KPoolParam K) := piProb (fun _ : Fin M.m => σ)
      let v : ℝ := ∫ μ, szMinNormSel M K μ 0 ∂πσ.toMeasure
      (v ∈ Icc (0 : ℝ) 1) ∧
      (∀ i : Fin (kPoolGridDim K r + 1),
        ∫ μ, szMinNormSel M K (Function.update μ 0 (kPoolGrid K r i)) 0 ∂πσ.toMeasure ≤ v) ∧
      (∀ φc : C(KPoolParam K, ℝ),
        ∫ p, φc (p.1 0) * (p.2 0).1 ∂(πσ.map (szGraphMap M K)).toMeasure =
          v * ∫ y, φc y ∂σ.toMeasure) :=
  sz_grid_nash_exists_aux M K (kPoolGridDim K r) (kPoolGrid K r)

private lemma sz_symmetrize_equiv {X : Type*} {m : ℕ}
    (g : (Fin m → X) → (Fin m → ℝ)) (τ : Equiv.Perm (Fin m)) (μ : Fin m → X) (j : Fin m) :
    ∑ π : Equiv.Perm (Fin m), g ((μ ∘ τ) ∘ π) (π.symm j) =
      ∑ π : Equiv.Perm (Fin m), g (μ ∘ π) (π.symm (τ j)) := by
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π => ?_
  have h1 : (μ ∘ τ) ∘ π = μ ∘ (Equiv.mulLeft τ π) := funext fun k => rfl
  have h2 : (Equiv.mulLeft τ π).symm (τ j) = π.symm j := by
    change (τ * π)⁻¹ (τ j) = π.symm j
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    exact congrArg (fun k => π.symm k) (τ.symm_apply_apply j)
  rw [h1, h2]

/-- Disintegration + `S_m`-symmetrization step of the Simon–Zame construction. -/
private lemma sz_condKernel_symmetrize (M : Market) (K : ℕ)
    (σstar : ProbabilityMeasure (KPoolParam K)) (vstar : ℝ)
    (Λstar : ProbabilityMeasure ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI)))
    (hΛ_fst : Λstar.toMeasure.fst = (piProb (fun _ : Fin M.m => σstar)).toMeasure)
    (hΛ_perm : ∀ π : Equiv.Perm (Fin M.m),
      Measure.map (fun p : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) => (p.1 ∘ π, p.2 ∘ π))
        (Λstar : Measure _) = (Λstar : Measure _))
    (hΛ_supp : (Λstar : Measure _) (szGrBox M K)ᶜ = 0)
    (htest_Λ : ∀ φc : C(KPoolParam K, ℝ),
      ∫ p, φc (p.1 0) * (p.2 0).1 ∂(Λstar : Measure ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI))) =
        vstar * ∫ x, φc x ∂(σstar : Measure (KPoolParam K))) :
    ∃ qStar : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ),
      Measurable qStar ∧
      (∀ (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K), qStar (μ ∘ π) = (qStar μ) ∘ π) ∧
      (∀ᵐ μ ∂(piProb (fun _ : Fin M.m => σstar) : Measure _), qStar μ ∈ srPayoffConv M K μ) ∧
      (∀ μ j, |qStar μ j| ≤ 1) ∧
      (∀ φc : C(KPoolParam K, ℝ),
        ∫ μ, φc (μ 0) * qStar μ 0 ∂(piProb (fun _ : Fin M.m => σstar) : Measure _) =
          vstar * ∫ x, φc x ∂(σstar : Measure (KPoolParam K))) := by
  let πσstar : ProbabilityMeasure (Fin M.m → KPoolParam K) := piProb (fun _ : Fin M.m => σstar)
  let κ : Kernel (Fin M.m → KPoolParam K) (Fin M.m → UnitI) := (Λstar : Measure _).condKernel
  let κMean : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ) := fun μ => ∫ u, szBoxToVec u ∂(κ μ)
  have hκMean_meas : Measurable κMean :=
    ((szBoxToVec_continuous.comp continuous_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hκMean_coord : ∀ (ν : Fin M.m → KPoolParam K) (k : Fin M.m),
      κMean ν k = ∫ u, (u k).1 ∂(κ ν) := fun ν k => by
    have hint_b : Integrable (szBoxToVec (m := M.m)) (κ ν) :=
      szBoxToVec_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M.m => ℝ) k).integral_comp_comm hint_b).symm
  have hκMean_bd : ∀ (ν : Fin M.m → KPoolParam K) (k : Fin M.m), |κMean ν k| ≤ 1 := fun ν k => by
    rw [hκMean_coord ν k]
    calc |∫ u, (u k).1 ∂(κ ν)|
        ≤ ∫ u, |(u k).1| ∂(κ ν) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u : Fin M.m → UnitI => (u k).1)
      _ ≤ ∫ _u, (1 : ℝ) ∂(κ ν) :=
          integral_mono ((continuous_subtype_val.comp (continuous_apply k)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).abs (integrable_const 1)
            (fun u => by rw [abs_of_nonneg (u k).2.1]; exact (u k).2.2)
      _ = 1 := by simp
  let qStar : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ) := fun μ j =>
    (1 / (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ)) *
      ∑ π : Equiv.Perm (Fin M.m), κMean (μ ∘ π) (π.symm j)
  have hqStar_meas : Measurable qStar := by
    refine measurable_pi_iff.mpr fun j => measurable_const.mul ?_
    refine Finset.measurable_sum Finset.univ fun π _ => ?_
    exact ((measurable_pi_apply (π.symm j)).comp hκMean_meas).comp
      (measurable_pi_iff.mpr fun k => measurable_pi_apply (π k))
  have hqStar_eqv : ∀ (τ : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K),
      qStar (μ ∘ τ) = (qStar μ) ∘ τ := by
    intro τ μ; funext j
    dsimp only [qStar, Function.comp_apply]
    exact congrArg _ (sz_symmetrize_equiv κMean τ μ j)
  have hκMean_ae_mem : ∀ᵐ μ ∂(πσstar : Measure (Fin M.m → KPoolParam K)),
      κMean μ ∈ srPayoffConv M K μ := by
    have hlint := Measure.lintegral_condKernel_mem (ρ := (Λstar : Measure _))
      (szGrBox_isClosed M K).measurableSet.compl
    rw [hΛ_supp, hΛ_fst] at hlint
    have hae_null : ∀ᵐ μ ∂(πσstar : Measure (Fin M.m → KPoolParam K)),
        κ μ {u | (μ, u) ∈ (szGrBox M K)ᶜ} = 0 :=
      (lintegral_eq_zero_iff
        (Kernel.measurable_kernel_prodMk_left (szGrBox_isClosed M K).measurableSet.compl)).mp hlint
    filter_upwards [hae_null] with μ hμ_null
    have hmap_supp : Measure.map (szBoxToVec (m := M.m)) (κ μ) (srPayoffConv M K μ)ᶜ = 0 := by
      rw [Measure.map_apply szBoxToVec_continuous.measurable
        (srPayoffConv_compact M K μ).isClosed.measurableSet.compl]
      exact hμ_null
    have hκ_int : ∫ u, u ∂(Measure.map (szBoxToVec (m := M.m)) (κ μ)) = κMean μ :=
      integral_map szBoxToVec_continuous.measurable.aemeasurable aestronglyMeasurable_id
    have : IsProbabilityMeasure (Measure.map (szBoxToVec (m := M.m)) (κ μ)) :=
      ⟨by rw [Measure.map_apply szBoxToVec_continuous.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [← hκ_int]
    exact integral_mem_of_ae_mem_compact_convex
      (srPayoffConv_compact M K μ) (srPayoffConv_convex M K μ) hmap_supp
  have hqStar_ae_mem : ∀ᵐ μ ∂(πσstar : Measure (Fin M.m → KPoolParam K)),
      qStar μ ∈ srPayoffConv M K μ := by
    have hall_π : ∀ᵐ μ ∂(πσstar : Measure (Fin M.m → KPoolParam K)),
        ∀ π : Equiv.Perm (Fin M.m), κMean (μ ∘ π) ∈ srPayoffConv M K (μ ∘ π) := by
      rw [ae_all_iff]; intro π
      have hmp : MeasurePreserving (fun μ : Fin M.m → KPoolParam K => μ ∘ π)
          (πσstar : Measure _) (πσstar : Measure _) :=
        ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply (π j), map_comp_perm_piProb σstar π⟩
      exact hmp.quasiMeasurePreserving.ae hκMean_ae_mem
    filter_upwards [hall_π] with μ hμ
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin M.m))
    have hrew : qStar μ = ∑ π : Equiv.Perm (Fin M.m),
        (1 / (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ)) • (κMean (μ ∘ π) ∘ π.symm) := by
      funext j; simp [qStar, Finset.mul_sum]
    rw [hrew]
    refine (srPayoffConv_convex M K μ).sum_mem (fun _ _ => div_nonneg zero_le_one hcard_pos.le)
      (by simp) (fun π _ => ?_)
    refine (srPayoffConv_equivariant M K π μ _).mpr ?_
    have : (κMean (μ ∘ π) ∘ π.symm) ∘ π = κMean (μ ∘ π) := by ext j : 1; simp
    rw [this]; exact hμ π
  have hqStar_bd : ∀ μ j, |qStar μ j| ≤ 1 := fun μ j => by
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin M.m))
    dsimp only [qStar]
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one hcard_pos)]
    calc (1 / (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ)) *
            |∑ π : Equiv.Perm (Fin M.m), κMean (μ ∘ π) (π.symm j)|
        ≤ (1 / (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ)) *
            ∑ π : Equiv.Perm (Fin M.m), |κMean (μ ∘ π) (π.symm j)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ)) * ∑ _π : Equiv.Perm (Fin M.m), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hκMean_bd (μ ∘ π) (π.symm j)) (by positivity)
      _ = 1 := by simp
  have htest_qStar : ∀ φc : C(KPoolParam K, ℝ),
      ∫ μ, φc (μ 0) * qStar μ 0 ∂(πσstar : Measure _) = vstar * ∫ x, φc x ∂(σstar : Measure (KPoolParam K)) := by
    intro φc
    have hperm_term : ∀ π : Equiv.Perm (Fin M.m),
        ∫ μ, φc (μ 0) * κMean (μ ∘ π) (π.symm 0) ∂(πσstar : Measure _) =
          vstar * ∫ x, φc x ∂(σstar : Measure (KPoolParam K)) := by
      intro π
      have hmeas_int : Measurable (fun μ : Fin M.m → KPoolParam K => φc (μ (π.symm 0)) * κMean μ (π.symm 0)) :=
        (φc.continuous.measurable.comp (measurable_pi_apply (π.symm 0))).mul
          ((measurable_pi_apply (π.symm 0)).comp hκMean_meas)
      have hperm_meas : Measurable (fun μ : Fin M.m → KPoolParam K => μ ∘ π) :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply (π j)
      have hchg := integral_map (μ := (piProb (fun _ : Fin M.m => σstar)).toMeasure)
        hperm_meas.aemeasurable hmeas_int.aestronglyMeasurable
      rw [map_comp_perm_piProb σstar π] at hchg
      have hint_Λ : Integrable (fun p : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) =>
          φc (p.1 (π.symm 0)) * (p.2 (π.symm 0)).1) Λstar.toMeasure :=
        ((φc.continuous.comp ((continuous_apply (π.symm 0)).comp continuous_fst)).mul
          (continuous_subtype_val.comp ((continuous_apply (π.symm 0)).comp continuous_snd))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hdis : ∫ μ, (∫ u, φc (μ (π.symm 0)) * (u (π.symm 0)).1 ∂(κ μ)) ∂Λstar.toMeasure.fst =
          ∫ p, φc (p.1 (π.symm 0)) * (p.2 (π.symm 0)).1 ∂Λstar.toMeasure :=
        Measure.integral_condKernel hint_Λ
      rw [hΛ_fst] at hdis
      have hact_meas : Measurable (fun p : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) =>
          (p.1 ∘ π.symm, p.2 ∘ π.symm)) :=
        (measurable_pi_iff.mpr fun j => (measurable_pi_apply (π.symm j)).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun j => (measurable_pi_apply (π.symm j)).comp measurable_snd)
      have h0_cont : Continuous (fun p : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) =>
          φc (p.1 0) * (p.2 0).1) :=
        (φc.continuous.comp ((continuous_apply 0).comp continuous_fst)).mul
          (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))
      have hinv := integral_map (μ := Λstar.toMeasure) hact_meas.aemeasurable h0_cont.aestronglyMeasurable
      rw [hΛ_perm π.symm] at hinv
      calc ∫ μ, φc (μ 0) * κMean (μ ∘ π) (π.symm 0) ∂πσstar.toMeasure
          = ∫ μ, φc (μ (π.symm 0)) * κMean μ (π.symm 0) ∂πσstar.toMeasure := by
            rw [hchg]; congr 1; ext μ; simp
        _ = ∫ μ, (∫ u, φc (μ (π.symm 0)) * (u (π.symm 0)).1 ∂(κ μ)) ∂πσstar.toMeasure := by
            refine integral_congr_ae (Eventually.of_forall fun μ => ?_)
            dsimp only; rw [integral_const_mul, hκMean_coord μ (π.symm 0)]
        _ = ∫ p, φc (p.1 (π.symm 0)) * (p.2 (π.symm 0)).1 ∂Λstar.toMeasure := hdis
        _ = ∫ p, φc (p.1 0) * (p.2 0).1 ∂Λstar.toMeasure := hinv.symm
        _ = vstar * ∫ x, φc x ∂σstar.toMeasure := htest_Λ φc
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin M.m))
    have hrew : (fun μ => φc (μ 0) * qStar μ 0) = fun μ =>
        (1 / (Fintype.card (Equiv.Perm (Fin M.m)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin M.m), φc (μ 0) * κMean (μ ∘ π) (π.symm 0) := by
      ext μ; dsimp only [qStar]; rw [← mul_assoc, mul_comm (φc (μ 0)), mul_assoc, Finset.mul_sum]
    have hint_t : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin M.m))),
        Integrable (fun μ => φc (μ 0) * κMean (μ ∘ π) (π.symm 0)) (πσstar : Measure _) := fun π _ => by
      let φb : BoundedContinuousFunction (KPoolParam K) ℝ := BoundedContinuousFunction.mkOfCompact φc
      refine Integrable.of_bound
        ((φc.continuous.measurable.comp (measurable_pi_apply 0)).mul
          (((measurable_pi_apply (π.symm 0)).comp hκMean_meas).comp
            (measurable_pi_iff.mpr fun j => measurable_pi_apply (π j)))).aestronglyMeasurable ‖φb‖
        (Eventually.of_forall fun μ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hκMean_bd (μ ∘ π) (π.symm 0))).trans
            (φb.norm_coe_le_norm (μ 0)))
    have hint_sum : ∫ μ, (∑ π : Equiv.Perm (Fin M.m), φc (μ 0) * κMean (μ ∘ π) (π.symm 0)) ∂πσstar.toMeasure =
        ∑ π : Equiv.Perm (Fin M.m), ∫ μ, φc (μ 0) * κMean (μ ∘ π) (π.symm 0) ∂πσstar.toMeasure := by
      have hgen : ∀ s : Finset (Equiv.Perm (Fin M.m)),
          Integrable (fun μ => ∑ π ∈ s, φc (μ 0) * κMean (μ ∘ π) (π.symm 0)) πσstar.toMeasure ∧
          ∫ μ, (∑ π ∈ s, φc (μ 0) * κMean (μ ∘ π) (π.symm 0)) ∂πσstar.toMeasure =
            ∑ π ∈ s, ∫ μ, φc (μ 0) * κMean (μ ∘ π) (π.symm 0) ∂πσstar.toMeasure := by
        intro s
        induction s using Finset.cons_induction with
        | empty => exact ⟨by simp, by simp⟩
        | cons a s ha ih =>
          simp_rw [Finset.sum_cons]
          exact ⟨(hint_t a (Finset.mem_univ a)).add ih.1,
            by rw [integral_add (hint_t a (Finset.mem_univ a)) ih.1, ih.2]⟩
      exact (hgen Finset.univ).2
    rw [hrew, integral_const_mul, hint_sum]
    simp_rw [hperm_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  exact ⟨qStar, hqStar_meas, hqStar_eqv, hqStar_ae_mem, hqStar_bd, htest_qStar⟩

private lemma sz_assemble_hPay_ae (M : Market) (K : ℕ)
    (σstar : ProbabilityMeasure (KPoolParam K)) (vstar : ℝ)
    (qStar : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ))
    (hqStar_meas : Measurable qStar)
    (hqStar_bd : ∀ μ j, |qStar μ j| ≤ 1)
    (htest_qStar : ∀ φc : C(KPoolParam K, ℝ),
      ∫ μ, φc (μ 0) * qStar μ 0 ∂(piProb (fun _ : Fin M.m => σstar)).toMeasure =
        vstar * ∫ x, φc x ∂σstar.toMeasure)
    (hupd_meas : Measurable (fun p : KPoolParam K × (Fin M.m → KPoolParam K) => Function.update p.2 0 p.1)) :
    (fun x0 : KPoolParam K =>
      ∫ μ, qStar (Function.update μ 0 x0) 0 ∂(piProb (fun _ : Fin M.m => σstar)).toMeasure) =ᵐ[σstar.toMeasure]
      fun _ => vstar := by
  set πm : Measure (Fin M.m → KPoolParam K) := (piProb (fun _ : Fin M.m => σstar)).toMeasure with hπm_def
  have : IsProbabilityMeasure πm := by rw [hπm_def]; infer_instance
  let hPay : KPoolParam K → ℝ := fun x0 => ∫ μ, qStar (Function.update μ 0 x0) 0 ∂πm
  have hhPay_meas : Measurable hPay :=
    (((measurable_pi_apply 0).comp hqStar_meas).comp hupd_meas).stronglyMeasurable.integral_prod_right'.measurable
  have hbd : ∀ x0 : KPoolParam K, |hPay x0| ≤ 1 := fun x0 => by
    have hmeas_x : Measurable (fun μ : Fin M.m → KPoolParam K => qStar (Function.update μ 0 x0) 0) :=
      ((measurable_pi_apply 0).comp hqStar_meas).comp (hupd_meas.comp (measurable_const.prodMk measurable_id))
    have hint_x : Integrable (fun μ => |qStar (Function.update μ 0 x0) 0|) πm :=
      (Integrable.of_bound hmeas_x.aestronglyMeasurable 1 (Eventually.of_forall fun μ => hqStar_bd _ 0)).abs
    have h1 : |∫ μ, qStar (Function.update μ 0 x0) 0 ∂πm| ≤ ∫ μ, |qStar (Function.update μ 0 x0) 0| ∂πm := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun μ => qStar (Function.update μ 0 x0) 0)
    have h2 : ∫ μ, |qStar (Function.update μ 0 x0) 0| ∂πm ≤ ∫ _μ, (1 : ℝ) ∂πm :=
      integral_mono hint_x (integrable_const 1) (fun μ => hqStar_bd _ 0)
    have h3 : ∫ _μ, (1 : ℝ) ∂πm = 1 := by simp
    exact h1.trans (h2.trans_eq h3)
  refine ae_eq_const_of_forall_continuous_mul_integral_eq σstar hhPay_meas (C := 1) hbd vstar (fun φc => ?_)
  let φb : BoundedContinuousFunction (KPoolParam K) ℝ := BoundedContinuousFunction.mkOfCompact φc
  have hint_p : Integrable (fun p : KPoolParam K × (Fin M.m → KPoolParam K) =>
      φc p.1 * qStar (Function.update p.2 0 p.1) 0)
      (σstar.toMeasure.prod πm) :=
    Integrable.of_bound
      ((φc.continuous.measurable.comp measurable_fst).mul
        (((measurable_pi_apply 0).comp hqStar_meas).comp hupd_meas)).aestronglyMeasurable ‖φb‖
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hqStar_bd _ 0)).trans (φb.norm_coe_le_norm p.1))
  have hstep := integral_map (μ := σstar.toMeasure.prod πm) hupd_meas.aemeasurable
    ((φc.continuous.measurable.comp (measurable_pi_apply 0)).mul
      ((measurable_pi_apply 0).comp hqStar_meas)).aestronglyMeasurable
  have hmap_eq : Measure.map (fun p : KPoolParam K × (Fin M.m → KPoolParam K) => Function.update p.2 0 p.1)
      (σstar.toMeasure.prod πm) = πm := by
    rw [hπm_def]; exact map_prod_update_zero_piProb (m := M.m) σstar
  rw [hmap_eq] at hstep
  have hs1 : ∫ x0, φc x0 * hPay x0 ∂σstar.toMeasure =
      ∫ x0, (∫ μ, φc x0 * qStar (Function.update μ 0 x0) 0 ∂πm) ∂σstar.toMeasure :=
    integral_congr_ae (Eventually.of_forall fun x0 => (integral_const_mul _ _).symm)
  have hs2 : ∫ x0, (∫ μ, φc x0 * qStar (Function.update μ 0 x0) 0 ∂πm) ∂σstar.toMeasure =
      ∫ p, φc p.1 * qStar (Function.update p.2 0 p.1) 0 ∂(σstar.toMeasure.prod πm) :=
    (MeasureTheory.integral_prod _ hint_p).symm
  have hs3 : ∫ p, φc p.1 * qStar (Function.update p.2 0 p.1) 0 ∂(σstar.toMeasure.prod πm) =
      ∫ p, φc (Function.update p.2 0 p.1 0) * qStar (Function.update p.2 0 p.1) 0 ∂(σstar.toMeasure.prod πm) :=
    integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [Function.update_self])
  exact (hs1.trans (hs2.trans (hs3.trans hstep.symm))).trans (by rw [hπm_def]; exact htest_qStar φc)

private lemma sz_assemble_hNull_ae (M : Market) (K : ℕ)
    (σstar : ProbabilityMeasure (KPoolParam K))
    (Nset : Set (Fin M.m → KPoolParam K))
    (hN_meas : MeasurableSet Nset)
    (hN_null : (piProb (fun _ : Fin M.m => σstar)).toMeasure Nset = 0)
    (hupd_meas : Measurable (fun p : KPoolParam K × (Fin M.m → KPoolParam K) => Function.update p.2 0 p.1)) :
    ∀ᵐ x0 ∂σstar.toMeasure,
      (∫⁻ μ, Nset.indicator (1 : (Fin M.m → KPoolParam K) → ℝ≥0∞) (Function.update μ 0 x0)
        ∂(piProb (fun _ : Fin M.m => σstar)).toMeasure) = 0 := by
  set πm : Measure (Fin M.m → KPoolParam K) := (piProb (fun _ : Fin M.m => σstar)).toMeasure with hπm_def
  have : IsProbabilityMeasure πm := by rw [hπm_def]; infer_instance
  let hNull : KPoolParam K → ℝ≥0∞ := fun x0 =>
    ∫⁻ μ, Nset.indicator (1 : (Fin M.m → KPoolParam K) → ℝ≥0∞) (Function.update μ 0 x0) ∂πm
  have hhNull_meas : Measurable hNull :=
    ((measurable_const.indicator hN_meas).comp hupd_meas).lintegral_prod_right'
  have hmap_eq : Measure.map (fun p : KPoolParam K × (Fin M.m → KPoolParam K) => Function.update p.2 0 p.1)
      (σstar.toMeasure.prod πm) = πm := by
    rw [hπm_def]; exact map_prod_update_zero_piProb (m := M.m) σstar
  have hlm : ∫⁻ μ, Nset.indicator (1 : (Fin M.m → KPoolParam K) → ℝ≥0∞) μ ∂πm =
      ∫⁻ p, Nset.indicator (1 : (Fin M.m → KPoolParam K) → ℝ≥0∞) (Function.update p.2 0 p.1)
        ∂(σstar.toMeasure.prod πm) := by
    have hind : Measurable (Nset.indicator (1 : (Fin M.m → KPoolParam K) → ℝ≥0∞)) :=
      measurable_const.indicator hN_meas
    have h := lintegral_map (μ := σstar.toMeasure.prod πm) hind hupd_meas
    rwa [hmap_eq] at h
  have hlint0 : ∫⁻ x0, hNull x0 ∂σstar.toMeasure = 0 := by
    have hprod := (MeasureTheory.lintegral_prod (μ := σstar.toMeasure) (ν := πm)
      (f := fun p : KPoolParam K × (Fin M.m → KPoolParam K) =>
        Nset.indicator (1 : (Fin M.m → KPoolParam K) → ℝ≥0∞) (Function.update p.2 0 p.1))
      ((measurable_const.indicator hN_meas).comp hupd_meas).aemeasurable).symm
    rw [hprod, ← hlm, lintegral_indicator_one hN_meas, hπm_def]
    exact hN_null
  exact (lintegral_eq_zero_iff hhNull_meas).mp hlint0

/-- Assembly step: given the on-path symmetrized rule `qStar` and off-path punishment bound
`hmin_bound`, patch `qStar` on the Borel permutation-invariant partition `(G^m \ N, B_i, rest)`
using `szPunishSel` and `szMinNormSel`. -/
private lemma sz_assemble_rule (M : Market) (K : ℕ)
    (σstar : ProbabilityMeasure (KPoolParam K)) (vstar : ℝ)
    (qStar : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ))
    (hqStar_meas : Measurable qStar)
    (hqStar_eqv : ∀ (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K), qStar (μ ∘ π) = (qStar μ) ∘ π)
    (hqStar_ae_mem : ∀ᵐ μ ∂(piProb (fun _ : Fin M.m => σstar) : Measure _), qStar μ ∈ srPayoffConv M K μ)
    (hqStar_bd : ∀ μ j, |qStar μ j| ≤ 1)
    (htest_qStar : ∀ φc : C(KPoolParam K, ℝ),
      ∫ μ, φc (μ 0) * qStar μ 0 ∂(piProb (fun _ : Fin M.m => σstar) : Measure _) =
        vstar * ∫ x, φc x ∂(σstar : Measure (KPoolParam K)))
    (hmin_bound : ∀ μ₀ : KPoolParam K,
      ∫ μ, szMinCoord M K 0 (Function.update μ 0 μ₀) ∂(piProb (fun _ : Fin M.m => σstar) : Measure _) ≤ vstar) :
    ∃ q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ),
      Measurable q ∧
      (∀ (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K), q (μ ∘ π) = (q μ) ∘ π) ∧
      (∀ μ : Fin M.m → KPoolParam K, q μ ∈ srPayoffConv M K μ) ∧
      (∀ μ₀ : KPoolParam K,
        ∫ μ, q (Function.update μ 0 μ₀) 0 ∂(piProb (fun _ : Fin M.m => σstar) : Measure _) ≤
          ∫ μ, q μ 0 ∂(piProb (fun _ : Fin M.m => σstar) : Measure _)) := by
  let πσstar : ProbabilityMeasure (Fin M.m → KPoolParam K) := piProb (fun _ : Fin M.m => σstar)
  let Nset : Set (Fin M.m → KPoolParam K) := {μ | qStar μ ∉ srPayoffConv M K μ}
  have hN_meas : MeasurableSet Nset := by
    have heq : Nset = (fun μ => (μ, qStar μ)) ⁻¹'
        {p : (Fin M.m → KPoolParam K) × (Fin M.m → ℝ) | p.2 ∈ srPayoffConv M K p.1}ᶜ := rfl
    rw [heq]
    exact (srPayoffConv_isClosed_graph M K).measurableSet.compl.preimage (measurable_id.prodMk hqStar_meas)
  have hN_null : πσstar.toMeasure Nset = 0 := by
    rw [ae_iff] at hqStar_ae_mem; exact hqStar_ae_mem
  have hN_perm : ∀ (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K),
      (μ ∘ π) ∈ Nset ↔ μ ∈ Nset := fun π μ => by
    simp only [Nset, Set.mem_ofPred_eq, hqStar_eqv π μ]
    exact not_congr (srPayoffConv_equivariant M K π μ (qStar μ)).symm
  have hupd_meas : Measurable (fun p : KPoolParam K × (Fin M.m → KPoolParam K) => Function.update p.2 0 p.1) :=
    measurable_pi_iff.mpr fun j => by
      by_cases hj : j = 0
      · subst hj; simpa using measurable_fst
      · have hfn : (fun p : KPoolParam K × (Fin M.m → KPoolParam K) => Function.update p.2 0 p.1 j) = fun p => p.2 j := by
          funext p; simp [hj]
        rw [hfn]; exact (measurable_pi_apply j).comp measurable_snd
  let hPay : KPoolParam K → ℝ := fun x0 =>
    ∫ μ, qStar (Function.update μ 0 x0) 0 ∂πσstar.toMeasure
  have hhPay_meas : Measurable hPay :=
    (((measurable_pi_apply 0).comp hqStar_meas).comp hupd_meas).stronglyMeasurable.integral_prod_right'.measurable
  let hNull : KPoolParam K → ℝ≥0∞ := fun x0 =>
    ∫⁻ μ, Nset.indicator (1 : (Fin M.m → KPoolParam K) → ℝ≥0∞) (Function.update μ 0 x0) ∂πσstar.toMeasure
  have hhNull_meas : Measurable hNull :=
    ((measurable_const.indicator hN_meas).comp hupd_meas).lintegral_prod_right'
  let Gset : Set (KPoolParam K) := {x0 | hPay x0 = vstar ∧ hNull x0 = 0}
  have hG_meas : MeasurableSet Gset :=
    (hhPay_meas (measurableSet_singleton vstar)).inter (hhNull_meas (measurableSet_singleton (0 : ℝ≥0∞)))
  have hG_ae : ∀ᵐ x0 ∂σstar.toMeasure, x0 ∈ Gset := by
    have h1 := sz_assemble_hPay_ae M K σstar vstar qStar hqStar_meas hqStar_bd htest_qStar hupd_meas
    have h2 := sz_assemble_hNull_ae M K σstar Nset hN_meas hN_null hupd_meas
    filter_upwards [h1, h2] with x0 hx1 hx2
    exact ⟨hx1, hx2⟩
  let Gm : Set (Fin M.m → KPoolParam K) := Set.univ.pi (fun _ : Fin M.m => Gset)
  let GoodAll : Set (Fin M.m → KPoolParam K) := Gm \ Nset
  let SingleDev : Fin M.m → Set (Fin M.m → KPoolParam K) := fun i =>
    {μ | μ i ∉ Gset ∧ ∀ j : Fin M.m, j ≠ i → μ j ∈ Gset}
  have hGoodAll_meas : MeasurableSet GoodAll := (MeasurableSet.univ_pi fun _ => hG_meas).diff hN_meas
  have hSingle_meas : ∀ i : Fin M.m, MeasurableSet (SingleDev i) := fun i => by
    have heq : SingleDev i = ((fun μ : Fin M.m → KPoolParam K => μ i) ⁻¹' Gsetᶜ) ∩
        ⋂ j : Fin M.m, ⋂ _ : j ≠ i, ((fun μ : Fin M.m → KPoolParam K => μ j) ⁻¹' Gset) := by
      ext μ; simp [SingleDev]
    rw [heq]
    exact (hG_meas.compl.preimage (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hG_meas.preimage (measurable_pi_apply j))
  have hSingle_disj : ∀ {i j : Fin M.m} {μ : Fin M.m → KPoolParam K},
      μ ∈ SingleDev i → μ ∈ SingleDev j → i = j := by
    intro i j μ hi hj; by_contra hne
    exact hi.1 (hj.2 i hne)
  let q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ) := fun μ =>
    if μ ∈ GoodAll then qStar μ
    else if h : ∃ i : Fin M.m, μ ∈ SingleDev i then szPunishSel M K h.choose μ
    else szMinNormSel M K μ
  have hq_meas : Measurable q := by
    let AnySingle : Set (Fin M.m → KPoolParam K) := ⋃ i : Fin M.m, SingleDev i
    have hAny_meas : MeasurableSet AnySingle := MeasurableSet.iUnion hSingle_meas
    have hq_eq : q = fun μ =>
        GoodAll.indicator qStar μ +
        (∑ i : Fin M.m, (SingleDev i \ GoodAll).indicator (szPunishSel M K i) μ) +
        (GoodAll ∪ AnySingle)ᶜ.indicator (szMinNormSel M K) μ := by
      funext μ
      by_cases h1 : μ ∈ GoodAll
      · have hnot : ∀ i : Fin M.m, μ ∉ SingleDev i \ GoodAll := fun i h => h.2 h1
        have hnot2 : μ ∉ (GoodAll ∪ AnySingle)ᶜ := fun h => h (Or.inl h1)
        simp only [q, h1, ↓reduceIte, Set.indicator_of_mem, Set.indicator_of_notMem hnot2, add_zero]
        have hsum0 : ∑ i : Fin M.m, (SingleDev i \ GoodAll).indicator (szPunishSel M K i) μ = 0 :=
          Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hnot i) _
        rw [hsum0, add_zero]
      · by_cases h2 : ∃ i : Fin M.m, μ ∈ SingleDev i
        · have hi0 := h2.choose_spec
          have hmem_any : μ ∈ AnySingle := Set.mem_iUnion.mpr ⟨h2.choose, hi0⟩
          have hnot2 : μ ∉ (GoodAll ∪ AnySingle)ᶜ := fun h => h (Or.inr hmem_any)
          simp only [q, h1, ↓reduceIte, h2, ↓reduceDIte, Set.indicator_of_notMem h1, zero_add,
            Set.indicator_of_notMem hnot2, add_zero]
          rw [Finset.sum_eq_single h2.choose]
          · exact (Set.indicator_of_mem (s := SingleDev h2.choose \ GoodAll) ⟨hi0, h1⟩ (szPunishSel M K h2.choose)).symm
          · intro j _ hne
            exact Set.indicator_of_notMem (s := SingleDev j \ GoodAll)
              (fun h => hne (hSingle_disj h.1 hi0)) (szPunishSel M K j)
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hnot_any : μ ∉ AnySingle := by simpa [AnySingle] using h2
          have hmem_rest : μ ∈ (GoodAll ∪ AnySingle)ᶜ := by simp [h1, hnot_any]
          simp only [q, h1, ↓reduceIte, h2, ↓reduceDIte, Set.indicator_of_notMem h1, zero_add,
            Set.indicator_of_mem hmem_rest]
          have hsum0 : ∑ i : Fin M.m, (SingleDev i \ GoodAll).indicator (szPunishSel M K i) μ = 0 :=
            Finset.sum_eq_zero fun i _ =>
              Set.indicator_of_notMem (s := SingleDev i \ GoodAll) (fun h => h2 ⟨i, h.1⟩) (szPunishSel M K i)
          rw [hsum0, zero_add]
    rw [hq_eq]
    refine ((hqStar_meas.indicator hGoodAll_meas).add ?_).add
      ((szMinNormSel_measurable M K).indicator (hGoodAll_meas.union hAny_meas).compl)
    exact Finset.measurable_sum Finset.univ fun i _ =>
      (szPunishSel_measurable M K i).indicator ((hSingle_meas i).diff hGoodAll_meas)
  have hq_eqv : ∀ (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K), q (μ ∘ π) = (q μ) ∘ π := by
    intro π μ
    have hGm_iff : (μ ∘ π) ∈ Gm ↔ μ ∈ Gm := by
      simp only [Gm, Set.mem_pi, mem_univ, true_implies, Function.comp_apply]
      exact ⟨fun h j => by simpa using h (π.symm j), fun h j => h (π j)⟩
    have hGood_iff : (μ ∘ π) ∈ GoodAll ↔ μ ∈ GoodAll :=
      and_congr hGm_iff (not_congr (hN_perm π μ))
    have hSingle_iff : ∀ i : Fin M.m, (μ ∘ π) ∈ SingleDev i ↔ μ ∈ SingleDev (π i) := fun i => by
      simp only [SingleDev, Set.mem_ofPred_eq, Function.comp_apply]
      refine and_congr Iff.rfl ⟨fun h j hj => ?_, fun h j hj => h (π j) (fun heq => hj (π.injective heq))⟩
      have := h (π.symm j) (fun heq => hj (by rw [← heq, Equiv.apply_symm_apply]))
      simpa using this
    dsimp only [q]
    by_cases h1 : μ ∈ GoodAll
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hGood_iff.mpr h1) h),
          ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      exact hqStar_eqv π μ
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hGood_iff.mp h) h1),
          ite_eq_right_iff.mpr (fun h => absurd h h1)]
      by_cases h2 : ∃ i : Fin M.m, μ ∈ SingleDev i
      · have h2' : ∃ i : Fin M.m, (μ ∘ π) ∈ SingleDev i :=
          ⟨π.symm h2.choose, (hSingle_iff _).mpr (by simpa using h2.choose_spec)⟩
        simp only [h2, h2', ↓reduceDIte]
        have hch : π h2'.choose = h2.choose :=
          hSingle_disj ((hSingle_iff h2'.choose).mp h2'.choose_spec) h2.choose_spec
        rw [szPunishSel_equivariant M K π h2'.choose μ, hch]
      · have h2' : ¬ ∃ i : Fin M.m, (μ ∘ π) ∈ SingleDev i := fun ⟨i, hi⟩ =>
          h2 ⟨π i, (hSingle_iff i).mp hi⟩
        simp only [h2, h2', ↓reduceDIte]
        exact szMinNormSel_equivariant M K π μ
  have hq_mem : ∀ μ, q μ ∈ srPayoffConv M K μ := fun μ => by
    dsimp only [q]
    split_ifs with h1 h2
    · exact not_not.mp h1.2
    · exact (szPunishSel_spec M K h2.choose μ).1
    · exact szMinNormSel_mem M K μ
  have hae_G : ∀ᵐ μ ∂πσstar.toMeasure, ∀ j : Fin M.m, μ j ∈ Gset := by
    rw [ae_all_iff]; intro j
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin M.m => σstar.toMeasure) j).quasiMeasurePreserving.ae hG_ae
  have hdev_le : ∀ μ₀ : KPoolParam K,
      ∫ μ, q (Function.update μ 0 μ₀) 0 ∂πσstar.toMeasure ≤ vstar := by
    intro μ₀
    by_cases hμ₀ : μ₀ ∈ Gset
    · have hae_notN : ∀ᵐ μ ∂πσstar.toMeasure, Function.update μ 0 μ₀ ∉ Nset := by
        have h := (lintegral_eq_zero_iff ((measurable_const.indicator hN_meas).comp
          (hupd_meas.comp (measurable_const.prodMk measurable_id)))).mp hμ₀.2
        filter_upwards [h] with μ hμ hmem
        simp [Set.indicator_of_mem hmem] at hμ
      have hae_eq : (fun μ => q (Function.update μ 0 μ₀) 0) =ᵐ[πσstar.toMeasure]
          fun μ => qStar (Function.update μ 0 μ₀) 0 := by
        filter_upwards [hae_G, hae_notN] with μ hμG hμN
        have hmem_Good : Function.update μ 0 μ₀ ∈ GoodAll := by
          refine ⟨fun j _ => ?_, hμN⟩
          by_cases hj : j = 0
          · subst hj; simpa using hμ₀
          · simpa [hj] using hμG j
        simp [q, hmem_Good]
      rw [integral_congr_ae hae_eq]
      exact hμ₀.1.le
    · have hae_eq : (fun μ => q (Function.update μ 0 μ₀) 0) =ᵐ[πσstar.toMeasure]
          fun μ => szMinCoord M K 0 (Function.update μ 0 μ₀) := by
        filter_upwards [hae_G] with μ hμG
        have hnotGood : Function.update μ 0 μ₀ ∉ GoodAll :=
          fun h => hμ₀ (by simpa using h.1 0 (Set.mem_univ 0))
        have hsingle0 : Function.update μ 0 μ₀ ∈ SingleDev 0 :=
          ⟨by simpa using hμ₀, fun j hj => by simpa [hj] using hμG j⟩
        have hex : ∃ i : Fin M.m, Function.update μ 0 μ₀ ∈ SingleDev i := ⟨0, hsingle0⟩
        have hch : hex.choose = 0 := hSingle_disj hex.choose_spec hsingle0
        simp only [q, hnotGood, ↓reduceIte, hex, ↓reduceDIte, hch]
        exact (szPunishSel_spec M K 0 _).2.1
      rw [integral_congr_ae hae_eq]
      exact hmin_bound μ₀
  have heq_payoff : ∫ μ, q μ 0 ∂πσstar.toMeasure = vstar := by
    have hae_Good : ∀ᵐ μ ∂πσstar.toMeasure, μ ∈ GoodAll := by
      have hae_notN : ∀ᵐ μ ∂πσstar.toMeasure, μ ∉ Nset := by rw [ae_iff]; simpa using hN_null
      filter_upwards [hae_G, hae_notN] with μ h1 h2 using ⟨fun j _ => h1 j, h2⟩
    have hae_eq : (fun μ => q μ 0) =ᵐ[πσstar.toMeasure] fun μ => qStar μ 0 := by
      filter_upwards [hae_Good] with μ hμ; simp [q, hμ]
    rw [integral_congr_ae hae_eq]
    simpa using htest_qStar (ContinuousMap.const (KPoolParam K) (1 : ℝ))
  refine ⟨q, hq_meas, hq_eqv, hq_mem, fun μ₀ => ?_⟩
  rw [heq_payoff]; exact hdev_le μ₀

/-- **Main-Paper Proposition 6(ii) (`prop_sz_exist`)**:
For ANY market `M` (`m ≥ 2`, `n ≥ 2`) and ANY `K : ℕ` (`1 ≤ K`), there exist:
- a Borel measurable, `Equiv.Perm (Fin M.m)`-equivariant sharing rule
  `q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ)` with `∀ μ, q μ ∈ srPayoffConv M K μ`, AND
- a symmetric Borel probability measure `σ* : ProbabilityMeasure (KPoolParam K)`
such that for EVERY unilateral deviation `μ₀ : KPoolParam K`,
`∫ μ, q (Function.update μ 0 μ₀) 0 ∂(piProb (fun _ => σ*)) ≤ ∫ μ, q μ 0 ∂(piProb (fun _ => σ*))`. -/
theorem prop_sz_exist (M : Market) (K : ℕ) (_hK : 1 ≤ K) :
    ∃ (q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ))
      (σ : ProbabilityMeasure (KPoolParam K)),
      Measurable q ∧
      (∀ (π : Equiv.Perm (Fin M.m)) (μ : Fin M.m → KPoolParam K), q (μ ∘ π) = (q μ) ∘ π) ∧
      (∀ μ : Fin M.m → KPoolParam K, q μ ∈ srPayoffConv M K μ) ∧
      (∀ μ₀ : KPoolParam K,
        ∫ μ, q (Function.update μ 0 μ₀) 0 ∂(piProb (fun _ : Fin M.m => σ) : Measure (Fin M.m → KPoolParam K)) ≤
          ∫ μ, q μ 0 ∂(piProb (fun _ : Fin M.m => σ) : Measure (Fin M.m → KPoolParam K))) := by
  -- Step 1: Extract grid symmetric Nash equilibria via `sz_grid_nash_exists`
  choose xSeq hxSeq_mem hgrid_spec using fun r => sz_grid_nash_exists M K r
  let σSeq : ℕ → ProbabilityMeasure (KPoolParam K) := fun r => finDiscreteProb (kPoolGrid K r) (hxSeq_mem r)
  let πσSeq : ℕ → ProbabilityMeasure (Fin M.m → KPoolParam K) := fun r => piProb (fun _ : Fin M.m => σSeq r)
  let vSeqVal : ℕ → ℝ := fun r => ∫ μ, szMinNormSel M K μ 0 ∂(πσSeq r : Measure _)
  let vSeq : ℕ → UnitI := fun r => ⟨vSeqVal r, (hgrid_spec r).1⟩
  let ΛSeq : ℕ → ProbabilityMeasure ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI)) := fun r =>
    (πσSeq r).map (szGraphMap M K)
  -- Step 2: Prokhorov sequential compactness on `(σ_r, v_r, Λ_r)`
  obtain ⟨⟨σstar, vstarI, Λstar⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ.isSeqCompact :
      IsSeqCompact (Set.univ : Set (ProbabilityMeasure (KPoolParam K) × UnitI ×
        ProbabilityMeasure ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI)))))
      (fun r => Set.mem_univ (σSeq r, vSeq r, ΛSeq r))
  set vstar : ℝ := vstarI.1
  have hσ_lim : Tendsto (fun r => σSeq (φ r)) atTop (𝓝 σstar) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hv_lim : Tendsto (fun r => vSeqVal (φ r)) atTop (𝓝 vstar) :=
    (continuous_subtype_val.tendsto vstarI).comp
      ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hφ_lim))
  have hΛ_lim : Tendsto (fun r => ΛSeq (φ r)) atTop (𝓝 Λstar) :=
    (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hφ_lim)
  let πσstar : ProbabilityMeasure (Fin M.m → KPoolParam K) := piProb (fun _ : Fin M.m => σstar)
  have hπσ_lim : Tendsto (fun r => πσSeq (φ r)) atTop (𝓝 πσstar) :=
    tendsto_piProb M.m fun _ => hσ_lim
  -- Step 3: Verify marginal, permutation invariance, closed-graph support, and test identity for `Λstar`
  have hΛ_fst : Λstar.toMeasure.fst = πσstar.toMeasure := by
    have hmap_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hΛ_lim continuous_fst
    have hmap_eq : ∀ r, (ΛSeq (φ r)).map Prod.fst = πσSeq (φ r) := fun r => by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map Prod.fst (Measure.map (szGraphMap M K) (πσSeq (φ r) : Measure _)) = _
      rw [Measure.map_map continuous_fst.measurable (szGraphMap_measurable M K)]
      have : Prod.fst ∘ szGraphMap M K = id := rfl
      rw [this, Measure.map_id]
    simp_rw [hmap_eq] at hmap_lim
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmap_lim hπσ_lim)
  have hΛ_perm : ∀ π : Equiv.Perm (Fin M.m),
      Measure.map (fun p : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) => (p.1 ∘ π, p.2 ∘ π))
        (Λstar : Measure _) = (Λstar : Measure _) := by
    intro π
    let act : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) →
        (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) := fun p => (p.1 ∘ π, p.2 ∘ π)
    have hact_cont : Continuous act :=
      (continuous_pi fun j => (continuous_apply (π j)).comp continuous_fst).prodMk
        (continuous_pi fun j => (continuous_apply (π j)).comp continuous_snd)
    have hlim1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hΛ_lim hact_cont
    have heq_r : ∀ r, (ΛSeq (φ r)).map act = ΛSeq (φ r) := fun r => by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map act (Measure.map (szGraphMap M K) (πσSeq (φ r) : Measure _)) =
        Measure.map (szGraphMap M K) (πσSeq (φ r) : Measure _)
      rw [Measure.map_map hact_cont.measurable (szGraphMap_measurable M K)]
      have hcomm : act ∘ szGraphMap M K = szGraphMap M K ∘ (fun μ => μ ∘ π) := by
        funext μ; apply Prod.ext
        · rfl
        · funext j; apply Subtype.ext
          exact (congrFun (szMinNormSel_equivariant M K π μ) j).symm
      rw [hcomm, ← Measure.map_map (szGraphMap_measurable M K)
        (measurable_pi_iff.mpr fun j => measurable_pi_apply (π j)),
        map_comp_perm_piProb (σSeq (φ r)) π]
    simp_rw [heq_r] at hlim1
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim1 hΛ_lim)
  have hΛ_supp : (Λstar : Measure _) (szGrBox M K)ᶜ = 0 := by
    have h1 : ∀ r, (ΛSeq (φ r) : Measure _) (szGrBox M K) = 1 := fun r => by
      change Measure.map (szGraphMap M K) (πσSeq (φ r) : Measure _) (szGrBox M K) = 1
      rw [Measure.map_apply (szGraphMap_measurable M K) (szGrBox_isClosed M K).measurableSet]
      have hpre : szGraphMap M K ⁻¹' szGrBox M K = Set.univ := by
        ext μ; simp only [mem_preimage, Set.mem_ofPred_eq, mem_univ, iff_true, szGrBox]
        exact szMinNormSel_mem M K μ
      rw [hpre]; exact measure_univ
    have hlim_le := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hΛ_lim (szGrBox_isClosed M K)
    simp_rw [h1, Filter.limsup_const] at hlim_le
    exact (prob_compl_eq_zero_iff (szGrBox_isClosed M K).measurableSet).mpr (le_antisymm prob_le_one hlim_le)
  have htest_Λ : ∀ φc : C(KPoolParam K, ℝ),
      ∫ p, φc (p.1 0) * (p.2 0).1 ∂Λstar.toMeasure =
        vstar * ∫ x, φc x ∂σstar.toMeasure := by
    intro φc
    let Fb : BoundedContinuousFunction ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI)) ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun p => φc (p.1 0) * (p.2 0).1,
          (φc.continuous.comp ((continuous_apply 0).comp continuous_fst)).mul
            (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))⟩
    let φb : BoundedContinuousFunction (KPoolParam K) ℝ := BoundedContinuousFunction.mkOfCompact φc
    have hL_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ_lim) Fb
    have hR_lim := hv_lim.mul ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hσ_lim) φb)
    exact tendsto_nhds_unique (hL_lim.congr fun r => (hgrid_spec (φ r)).2.2 φc) hR_lim
  -- Step 4: Off-path lower bound `∫ μ, szMinCoord M K 0 (Function.update μ 0 μ₀) ∂πσstar ≤ vstar`
  have hmin_bound : ∀ μ₀ : KPoolParam K,
      ∫ μ, szMinCoord M K 0 (Function.update μ 0 μ₀) ∂(πσstar : Measure _) ≤ vstar := by
    intro μ₀
    choose idx hidx using fun r => kPoolGrid_dense K (φ r) μ₀
    have hμ₀_lim : Tendsto (fun r => kPoolGrid K (φ r) (idx r)) atTop (𝓝 μ₀) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hdiv : Tendsto (fun r : ℕ => (1 : ℝ) / ((φ r : ℝ) + 1)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun r : ℕ => ((φ r : ℝ) + 1)) atTop atTop := by
          have : Tendsto (fun r : ℕ => ((φ r + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
          simpa [Nat.cast_add] using this
        exact tendsto_const_nhds.div_atTop hnat
      obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hdiv) ε hε
      refine ⟨R, fun r hr => ?_⟩
      have h2 := hR r hr
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
      exact lt_of_le_of_lt (hidx r) h2
    let devPi : ℕ → ProbabilityMeasure (Fin M.m → KPoolParam K) := fun r =>
      piProb (fun j : Fin M.m => if j = 0 then diracProb (kPoolGrid K (φ r) (idx r)) else σSeq (φ r))
    let devPiStar : ProbabilityMeasure (Fin M.m → KPoolParam K) :=
      piProb (fun j : Fin M.m => if j = 0 then diracProb μ₀ else σstar)
    have hdevPi_lim : Tendsto devPi atTop (𝓝 devPiStar) :=
      tendsto_piProb M.m fun j => by
        by_cases hj : j = 0
        · subst hj; simpa using tendsto_diracProb hμ₀_lim
        · simpa [hj] using hσ_lim
    let Λdev : ℕ → ProbabilityMeasure ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI)) := fun r =>
      (devPi r).map (szGraphMap M K)
    obtain ⟨ΛdevStar, _, ψ, hψ_mono, hΛdev_lim0⟩ :=
      (isCompact_univ.isSeqCompact : IsSeqCompact (Set.univ : Set (ProbabilityMeasure _)))
        (fun r => Set.mem_univ (Λdev r))
    have hΛdev_lim : Tendsto (fun r => Λdev (ψ r)) atTop (𝓝 ΛdevStar) := hΛdev_lim0
    have hΛdev_fst : ΛdevStar.toMeasure.fst = devPiStar.toMeasure := by
      have hm1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hΛdev_lim continuous_fst
      have heq : ∀ r, (Λdev (ψ r)).map Prod.fst = devPi (ψ r) := fun r => by
        apply ProbabilityMeasure.toMeasure_injective
        change Measure.map Prod.fst (Measure.map (szGraphMap M K) (devPi (ψ r)).toMeasure) = _
        rw [Measure.map_map continuous_fst.measurable (szGraphMap_measurable M K)]
        have : Prod.fst ∘ szGraphMap M K = id := rfl
        rw [this, Measure.map_id]
      simp_rw [heq] at hm1
      exact congrArg ProbabilityMeasure.toMeasure
        (tendsto_nhds_unique hm1 (hdevPi_lim.comp hψ_mono.tendsto_atTop))
    have hΛdev_supp : ΛdevStar.toMeasure (szGrBox M K)ᶜ = 0 := by
      have h1 : ∀ r, (Λdev (ψ r)).toMeasure (szGrBox M K) = 1 := fun r => by
        change Measure.map (szGraphMap M K) (devPi (ψ r)).toMeasure (szGrBox M K) = 1
        rw [Measure.map_apply (szGraphMap_measurable M K) (szGrBox_isClosed M K).measurableSet]
        have hpre : szGraphMap M K ⁻¹' szGrBox M K = Set.univ := by
          ext μ; simp only [mem_preimage, Set.mem_ofPred_eq, mem_univ, iff_true, szGrBox]
          exact szMinNormSel_mem M K μ
        rw [hpre]; exact measure_univ
      have hlim_le := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hΛdev_lim (szGrBox_isClosed M K)
      simp_rw [h1, Filter.limsup_const] at hlim_le
      exact (prob_compl_eq_zero_iff (szGrBox_isClosed M K).measurableSet).mpr (le_antisymm prob_le_one hlim_le)
    have hΛdev_pay_le : ∫ p, (p.2 0).1 ∂ΛdevStar.toMeasure ≤ vstar := by
      let f0 : BoundedContinuousFunction ((Fin M.m → KPoolParam K) × (Fin M.m → UnitI)) ℝ :=
        BoundedContinuousFunction.mkOfCompact
          ⟨fun p => (p.2 0).1, continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)⟩
      have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛdev_lim) f0
      refine le_of_tendsto_of_tendsto' hlim (hv_lim.comp hψ_mono.tendsto_atTop) fun r => ?_
      have hmap_r : ∫ p, (p.2 0).1 ∂(Measure.map (szGraphMap M K) (devPi (ψ r)).toMeasure) =
          ∫ μ, szMinNormSel M K μ 0 ∂(devPi (ψ r)).toMeasure := by
        have hcont_g : Continuous (fun p : (Fin M.m → KPoolParam K) × (Fin M.m → UnitI) => (p.2 0).1) :=
          continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
        exact integral_map (μ := (devPi (ψ r)).toMeasure) (szGraphMap_measurable M K).aemeasurable
          hcont_g.aestronglyMeasurable
      change ∫ p, (p.2 0).1 ∂(Measure.map (szGraphMap M K) (devPi (ψ r)).toMeasure) ≤ vSeqVal (φ (ψ r))
      rw [hmap_r]
      have hupd_eq := map_update_zero_piProb (m := M.m) (σSeq (φ (ψ r))) (kPoolGrid K (φ (ψ r)) (idx (ψ r)))
      have hmeas_u : Measurable (fun μ : Fin M.m → KPoolParam K =>
          Function.update μ 0 (kPoolGrid K (φ (ψ r)) (idx (ψ r)))) :=
        measurable_pi_iff.mpr fun j => by
          by_cases hj : j = 0
          · subst hj; simp
          · simpa [hj] using measurable_pi_apply j
      have hstep : ∫ μ, szMinNormSel M K μ 0 ∂(Measure.map
          (fun μ : Fin M.m → KPoolParam K => Function.update μ 0 (kPoolGrid K (φ (ψ r)) (idx (ψ r))))
          (πσSeq (φ (ψ r))).toMeasure) =
          ∫ μ, szMinNormSel M K (Function.update μ 0 (kPoolGrid K (φ (ψ r)) (idx (ψ r)))) 0
            ∂(πσSeq (φ (ψ r))).toMeasure :=
        integral_map (μ := (πσSeq (φ (ψ r))).toMeasure) hmeas_u.aemeasurable
          ((measurable_pi_apply 0).comp (szMinNormSel_measurable M K)).aestronglyMeasurable
      change ∫ μ, szMinNormSel M K μ 0 ∂(devPi (ψ r)).toMeasure ≤ vSeqVal (φ (ψ r))
      rw [← hupd_eq]
      exact hstep.le.trans ((hgrid_spec (φ (ψ r))).2.1 (idx (ψ r)))
    have hmin_meas : Measurable (szMinCoord M K 0) := by
      have heq : szMinCoord M K 0 = fun μ => szPunishSel M K 0 μ 0 := by
        ext μ; exact (szPunishSel_spec M K 0 μ).2.1.symm
      rw [heq]; exact (measurable_pi_apply 0).comp (szPunishSel_measurable M K 0)
    have hmin_bd : ∀ μ, |szMinCoord M K 0 μ| ≤ 1 := fun μ => by
      obtain ⟨⟨u, hu, heq⟩, _⟩ := szMinCoord_spec M K 0 μ
      have hb := srPayoffConv_subset_payoffBox M K μ hu 0 (Set.mem_univ 0)
      rw [← heq, abs_of_nonneg hb.1]; exact hb.2
    have hstep_upd : ∫ μ, szMinCoord M K 0 (Function.update μ 0 μ₀) ∂πσstar.toMeasure =
        ∫ μ, szMinCoord M K 0 μ ∂devPiStar.toMeasure := by
      have hmeas_u : Measurable (fun μ : Fin M.m → KPoolParam K => Function.update μ 0 μ₀) :=
        measurable_pi_iff.mpr fun j => by
          by_cases hj : j = 0
          · subst hj; simp
          · simpa [hj] using measurable_pi_apply j
      have h := integral_map (μ := πσstar.toMeasure) hmeas_u.aemeasurable hmin_meas.aestronglyMeasurable
      rw [map_update_zero_piProb (m := M.m) σstar μ₀] at h
      exact h.symm
    have hstep_fst : ∫ μ, szMinCoord M K 0 μ ∂devPiStar.toMeasure =
        ∫ p, szMinCoord M K 0 p.1 ∂ΛdevStar.toMeasure := by
      rw [← hΛdev_fst]
      exact integral_map (μ := ΛdevStar.toMeasure) continuous_fst.measurable.aemeasurable hmin_meas.aestronglyMeasurable
    rw [hstep_upd, hstep_fst]
    refine (integral_mono_ae
      (Integrable.of_bound (hmin_meas.comp measurable_fst).aestronglyMeasurable 1
        (Eventually.of_forall fun p => hmin_bd p.1))
      ((continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ?_).trans hΛdev_pay_le
    have hae_gr : ∀ᵐ p ∂ΛdevStar.toMeasure, p ∈ szGrBox M K := by rw [ae_iff]; exact hΛdev_supp
    filter_upwards [hae_gr] with p hp
    exact (szMinCoord_spec M K 0 p.1).2 (szBoxToVec p.2) hp
  -- Step 5: Disintegrate, symmetrize, and assemble the final rule `q`!
  obtain ⟨qStar, hqStar_meas, hqStar_eqv, hqStar_ae_mem, hqStar_bd, htest_qStar⟩ :=
    sz_condKernel_symmetrize M K σstar vstar Λstar hΛ_fst hΛ_perm hΛ_supp htest_Λ
  obtain ⟨q, hq_meas, hq_eqv, hq_mem, hq_nash⟩ :=
    sz_assemble_rule M K σstar vstar qStar hqStar_meas hqStar_eqv hqStar_ae_mem hqStar_bd htest_qStar hmin_bound
  exact ⟨q, σstar, hq_meas, hq_eqv, hq_mem, hq_nash⟩

/-- **Main-Paper Proposition 6(iii) (`prop_sz_singleton`)**:
At every mechanism profile `μ : Fin M.m → KPoolParam K` where all SR continuations induce the
same seller revenue vector `u` (`srPayoffSet M K μ = {u}`), `srPayoffConv M K μ = {u}` and hence
any sharing rule `q` with `q μ ∈ srPayoffConv M K μ` satisfies `q μ = u` with no randomization. -/
theorem prop_sz_singleton (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K)
    {u : Fin M.m → ℝ} (huniq : srPayoffSet M K μ = {u}) :
    srPayoffConv M K μ = {u} ∧
    ∀ q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ), q μ ∈ srPayoffConv M K μ → q μ = u := by
  have hch : srPayoffConv M K μ = {u} := by
    unfold srPayoffConv; rw [huniq, convexHull_singleton]
  exact ⟨hch, fun q hq => by rwa [hch, mem_singleton_iff] at hq⟩

end GeneralKPoolMixedEquilibrium

end AuctionCompetition

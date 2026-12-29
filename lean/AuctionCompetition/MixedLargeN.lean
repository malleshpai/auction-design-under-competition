import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.BindingReserves
import AuctionCompetition.PureAskingFail
import AuctionCompetition.DuopolyAskingPrices
import AuctionCompetition.MixedEquilibrium
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Theorem 7(ii): Large-`n` Convergence and Persistent Bottom Support of Duopoly Mixed Equilibria

Formalizes Theorem 7(ii) (`thm:largen_res`, Part (ii)) of Mallesh M. Pai,
*Auction Design under Competition* (`paper/auction-design-under-competition.tex`):

1. **Unique Continuation Outcomes & Mixed Accounting (`apBS`, `apWelfare`, `mixedAPRev`,
   `mixedAPBS`, `mixedAPWelfare`, `IsSymMixedAPEq`)**:
   - Uniqueness and joint continuity of continuation buyer surplus `apBS` and total welfare
     `apWelfare` on the compact asking-price square `APParam × APParam`, with zero outcomes at
     `min p₁.r p₂.r = 1`.
   - Exact accounting identity `apRev p₁ p₂ + apRev p₂ p₁ + apBS p₁ p₂ = apWelfare p₁ p₂`,
     nonnegativity `0 ≤ apRev ≤ 1`, `0 ≤ apBS`, `apWelfare ≤ 2`, and their mixed counterparts
     `2 * mixedAPRev + mixedAPBS = mixedAPWelfare ≤ 2`.
2. **Part A (`thm_mixed_largen_convergence`)**:
   - Uniform Border traffic lower bound `t₁ ≥ log n / (2 n)` for `SPA(1 - ε)` against any
     `p₂ : APParam`, giving `apRev (SPA(1 - ε)) p₂ ≥ (1 - ε) * (1 - 1 / √n)`.
   - Convergence of every sequence of symmetric mixed asking-price equilibria to the competitive
     limit: `mixedAPRev → 1`, `mixedAPBS → 0`, and `mixedAPWelfare → 2`.
3. **Part B (`thm_mixed_largen_bottom_support`)**:
   - When `M.a = 0`, defining `v2Inf M := sInf {v ∈ [0, 1] | 0 ≤ M.psi v} ∈ (0, 1)`, for every
     `0 < ε₀ < ε₂ < v2Inf M`, uniform deviation gain of `SPA(ε₂)` over all `(p₁, p₂)` with
     `p₁.β, p₂.β ≤ ε₀` of order `c₀ * (M.A ε₂)^n`.
   - Exponential persistent support lower bound
     `ENNReal.ofReal (c' * (M.A ε₂)^n) ≤ σ_n {p | ε₀ < p.β}` and strictly positive mass
     above `ε₀` for all `n ≥ N₀`.
4. **Bundled Main Theorem (`thm_mixed_largen`)**:
   - Combines Parts A and B into Theorem 7(ii).
-/

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal

namespace AuctionCompetition

/-! ### Section 1: Measurable Structure, Unique Continuation Outcomes, Continuity, and Mixed Accounting -/

section MixedOutcomes

/-- Symmetric mixed equilibrium predicate for the duopoly asking-price game `(Δ, apRev)`:
no pure asking-price mechanism `p₁ : APParam` achieves a strictly higher expected revenue
against `σ` than the equilibrium expected payoff. -/
def IsSymMixedAPEq (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) : Prop :=
  ∀ p₁ : APParam,
    ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam) ≤
      ∫ p₁', ∫ p₂, apRev M hm p₁' p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)

lemma APParam.spa_r (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (APParam.spa r hr0 hr1).r = r := rfl
lemma APParam.spa_β (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (APParam.spa r hr0 hr1).β = r := rfl

/-- Exact pool-average identity `n * poolAvg n x y * (y - x) = y ^ n - x ^ n`. -/
lemma mul_poolAvg_mul_sub {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    (n : ℝ) * poolAvg n x y * (y - x) = y ^ n - x ^ n := by
  unfold poolAvg
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  split_ifs with hxy
  · subst hxy; ring
  · have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    field_simp [hnR, hne]

/-- Exact unit-supply Border allocation identity for any asking-price mechanism `apMech p`:
`n * ∫_{M.a}^1 alloc M (apMech p) (effDist M θ j) v * θ.θ j v * M.f v = 1 - (effDist M θ j p.r) ^ M.n`. -/
lemma apMech_alloc_integral (M : Market) (p : APParam) (θ : VisitStrategy M) (j : Fin M.m) :
    (M.n : ℝ) * ∫ v in M.a..1, alloc M (apMech p) (effDist M θ j) v * θ.θ j v * M.f v =
      1 - (effDist M θ j p.r) ^ M.n := by
  let G := effDist M θ j
  let w : ℝ → ℝ := fun v => θ.θ j v * M.f v
  have hG_mono : MonotoneOn G (Iic 1) := vs_effDist_monotoneOn θ j
  have hG_nn : ∀ v ≤ 1, 0 ≤ G v := fun v hv => effDist_nonneg θ j hv
  have hG_le1 : ∀ v ≤ 1, G v ≤ 1 := fun v hv => effDist_le_one θ j hv
  have hint : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun v => alloc M (apMech p) G v * w v) volume c d := by
    intro c d hc0 hcd hd1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have hw_on : IntegrableOn w (Ioc c d) volume :=
      (θ.mul_f_intervalIntegrable j (hcd.trans hd1) hd1).1
    have hxm : AEStronglyMeasurable (alloc M (apMech p) G) (volume.restrict (Ioc c d)) :=
      (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn (hcd.trans hd1) hd1).1.aestronglyMeasurable
    refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv1 : v ≤ 1 := hv.2.trans hd1
    have hx0 := alloc_nonneg M (apMech p) G hG_nn hv1
    have hx1 := alloc_le_one M (apMech p) G hG_nn hG_le1 hv1
    have hw0 : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hw0]
    exact mul_le_of_le_one_left hw0 hx1
  have hmul : ∀ v, alloc M (apMech p) G v * θ.θ j v * M.f v = alloc M (apMech p) G v * w v :=
    fun v => by dsimp only [w]; ring
  change (M.n : ℝ) * ∫ v in M.a..1, alloc M (apMech p) G v * θ.θ j v * M.f v = 1 - (G p.r) ^ M.n
  simp_rw [hmul]
  have hzero_a : ∫ v in (0 : ℝ)..M.a, alloc M (apMech p) G v * w v = 0 := by
    rw [intervalIntegral_congr_Ioo M.ha0 (g := fun _ => (0 : ℝ)) (fun v hv => by
      dsimp only [w]; rw [M.hf_below v hv.2]; ring), intervalIntegral.integral_zero]
  have h01 : ∫ v in M.a..1, alloc M (apMech p) G v * w v =
      ∫ v in (0 : ℝ)..1, alloc M (apMech p) G v * w v := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 M.a le_rfl M.ha0 M.ha1.le) (hint M.a 1 M.ha0 M.ha1.le le_rfl)
    linarith
  rw [h01]
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 p.r le_rfl p.hr0 p.hr1) (hint p.r 1 p.hr0 p.hr1 le_rfl)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hint p.r p.β p.hr0 p.hrβ p.hβ1) (hint p.β 1 p.hβ0 p.hβ1 le_rfl)
  have hP1 : ∫ v in (0 : ℝ)..p.r, alloc M (apMech p) G v * w v = 0 := by
    rw [intervalIntegral_congr_Ioo p.hr0 (g := fun _ => (0 : ℝ)) (fun v hv => by
      rw [alloc_apMech_lt_r M p G hv.2, zero_mul]), intervalIntegral.integral_zero]
  have hP2 : ∫ v in p.r..p.β, alloc M (apMech p) G v * w v =
      poolAvg M.n (G p.r) (G p.β) * (G p.β - G p.r) := by
    rw [intervalIntegral_congr_Ioo p.hrβ (g := fun v => poolAvg M.n (G p.r) (G p.β) * w v)
      (fun v hv => by rw [alloc_apMech_in_pool M p G hv.1 hv.2]),
      intervalIntegral.integral_const_mul, ← effDist_sub θ j p.hr1 p.hβ1]
  have hP3 : (M.n : ℝ) * ∫ v in p.β..1, alloc M (apMech p) G v * w v = 1 - (G p.β) ^ M.n := by
    rw [intervalIntegral_congr_Ioo p.hβ1 (g := fun v => (G v) ^ (M.n - 1) * w v)
      (fun v hv => by rw [alloc_apMech_ge_β M p G hv.1.le])]
    exact effDist_pow_integral M θ j M.n (by have := M.hn; omega) p.β p.hβ1
  have hpool := mul_poolAvg_mul_sub (by have := M.hn; omega : 1 ≤ M.n) (G p.r) (G p.β)
  rw [← hsp1, hP1, zero_add, ← hsp2, mul_add, hP2, hP3, ← mul_assoc, hpool]
  ring

/-- Helper: integrability of `v * alloc`, `surplus`, and `payment` against `θ_j * f` on `[M.a, 1]`. -/
private lemma apMech_integrables (M : Market) (p : APParam) (θ : VisitStrategy M) (j : Fin M.m) :
    IntervalIntegrable (fun v => v * alloc M (apMech p) (effDist M θ j) v * θ.θ j v * M.f v) volume M.a 1 ∧
    IntervalIntegrable (fun v => θ.θ j v * surplus M (apMech p) (effDist M θ j) v * M.f v) volume M.a 1 ∧
    IntervalIntegrable (fun v => payment M (apMech p) (effDist M θ j) v * θ.θ j v * M.f v) volume M.a 1 := by
  let G := effDist M θ j
  let w : ℝ → ℝ := fun v => θ.θ j v * M.f v
  have hG_mono : MonotoneOn G (Iic 1) := vs_effDist_monotoneOn θ j
  have hG_nn : ∀ v ≤ 1, 0 ≤ G v := fun v hv => effDist_nonneg θ j hv
  have hG_le1 : ∀ v ≤ 1, G v ≤ 1 := fun v hv => effDist_le_one θ j hv
  have hw_on : IntegrableOn w (Ioc M.a 1) volume := (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).1
  have hxm : AEStronglyMeasurable (alloc M (apMech p) G) (volume.restrict (Ioc M.a 1)) :=
    (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn M.ha1.le le_rfl).1.aestronglyMeasurable
  have hsm : AEStronglyMeasurable (surplus M (apMech p) G) (volume.restrict (Ioc M.a 1)) :=
    ((surplus_continuousOn M (apMech p) G hG_mono hG_nn hG_le1).mono
      (fun v (hv : v ∈ Ioc M.a 1) => hv.2)).aestronglyMeasurable measurableSet_Ioc
  have h1 : IntervalIntegrable (fun v => v * alloc M (apMech p) G v * θ.θ j v * M.f v) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hmeas : AEStronglyMeasurable (fun v => v * alloc M (apMech p) G v * θ.θ j v * M.f v)
        (volume.restrict (Ioc M.a 1)) := by
      have heq : (fun v => v * alloc M (apMech p) G v * θ.θ j v * M.f v) =
          (fun v => (v * alloc M (apMech p) G v) * w v) := by ext v; dsimp [w]; ring
      rw [heq]
      exact ((continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul hxm).mul hw_on.aestronglyMeasurable
    refine hw_on.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv0 : 0 ≤ v := M.ha0.trans hv.1.le
    have hx0 := alloc_nonneg M (apMech p) G hG_nn hv.2
    have hx1 := alloc_le_one M (apMech p) G hG_nn hG_le1 hv.2
    have hw0 : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
    have hrew : v * alloc M (apMech p) G v * θ.θ j v * M.f v = (v * alloc M (apMech p) G v) * w v := by
      dsimp [w]; ring
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hv0 hx0), abs_of_nonneg hw0]
    exact mul_le_of_le_one_left hw0 (by nlinarith [hv.2])
  have h2 : IntervalIntegrable (fun v => θ.θ j v * surplus M (apMech p) G v * M.f v) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hmeas : AEStronglyMeasurable (fun v => θ.θ j v * surplus M (apMech p) G v * M.f v)
        (volume.restrict (Ioc M.a 1)) := by
      have heq : (fun v => θ.θ j v * surplus M (apMech p) G v * M.f v) =
          (fun v => surplus M (apMech p) G v * w v) := by ext v; dsimp [w]; ring
      rw [heq]; exact hsm.mul hw_on.aestronglyMeasurable
    refine hw_on.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv0 : 0 ≤ v := M.ha0.trans hv.1.le
    have hs0 : 0 ≤ surplus M (apMech p) G v :=
      intervalIntegral.integral_nonneg hv0 fun u hu => alloc_nonneg M (apMech p) G hG_nn (hu.2.trans hv.2)
    have hs1 : surplus M (apMech p) G v ≤ 1 := by
      calc ∫ u in (0 : ℝ)..v, alloc M (apMech p) G u
          ≤ ∫ _ in (0 : ℝ)..v, (1 : ℝ) := intervalIntegral.integral_mono_on hv0
            (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn zero_le_one hv.2)
            intervalIntegrable_const (fun u hu => alloc_le_one M (apMech p) G hG_nn hG_le1 (hu.2.trans hv.2))
        _ = v := by simp
        _ ≤ 1 := hv.2
    have hw0 : 0 ≤ w v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
    have hrew : θ.θ j v * surplus M (apMech p) G v * M.f v = surplus M (apMech p) G v * w v := by
      dsimp [w]; ring
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0, abs_of_nonneg hw0]
    exact mul_le_of_le_one_left hw0 hs1
  have h3 : IntervalIntegrable (fun v => payment M (apMech p) G v * θ.θ j v * M.f v) volume M.a 1 := by
    have heq : (fun v => payment M (apMech p) G v * θ.θ j v * M.f v) =
        (fun v => v * alloc M (apMech p) G v * θ.θ j v * M.f v -
          θ.θ j v * surplus M (apMech p) G v * M.f v) := by
      ext v; unfold payment; ring
    rw [heq]; exact h1.sub h2
  exact ⟨h1, h2, h3⟩

/-- Pointwise payment bounds `0 ≤ payment M (apMech p) G v ≤ v * alloc M (apMech p) G v` on `[0, 1]`. -/
lemma payment_apMech_bounds (M : Market) (p : APParam) (θ : VisitStrategy M) (j : Fin M.m)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ payment M (apMech p) (effDist M θ j) v ∧
    payment M (apMech p) (effDist M θ j) v ≤ v * alloc M (apMech p) (effDist M θ j) v := by
  let G := effDist M θ j
  have hG_mono := vs_effDist_monotoneOn θ j
  have hG_nn : ∀ u ≤ 1, 0 ≤ G u := fun u hu => effDist_nonneg θ j hu
  have hmono_x := vs_alloc_monotoneOn M (apMech p) G hG_mono hG_nn
  have hs0 : 0 ≤ surplus M (apMech p) G v :=
    intervalIntegral.integral_nonneg hv.1 fun u hu => alloc_nonneg M (apMech p) G hG_nn (hu.2.trans hv.2)
  have hs_le : surplus M (apMech p) G v ≤ v * alloc M (apMech p) G v := by
    calc ∫ u in (0 : ℝ)..v, alloc M (apMech p) G u
        ≤ ∫ _ in (0 : ℝ)..v, alloc M (apMech p) G v := intervalIntegral.integral_mono_on hv.1
          (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn zero_le_one hv.2)
          intervalIntegrable_const (fun u hu => hmono_x (hu.2.trans hv.2) hv.2 hu.2)
      _ = v * alloc M (apMech p) G v := by simp
  unfold payment
  exact ⟨by linarith, by linarith⟩

/-- Seller revenue bounds `0 ≤ sellerRev M (apMech p) θ j ≤ 1` for every `p`, `θ`, `j`. -/
lemma sellerRev_apMech_bounds (M : Market) (p : APParam) (θ : VisitStrategy M) (j : Fin M.m) :
    0 ≤ sellerRev M (apMech p) θ j ∧ sellerRev M (apMech p) θ j ≤ 1 := by
  let G := effDist M θ j
  have hG_mono := vs_effDist_monotoneOn θ j
  have hG_nn : ∀ u ≤ 1, 0 ≤ G u := fun u hu => effDist_nonneg θ j hu
  have hG_le1 : ∀ u ≤ 1, G u ≤ 1 := fun u hu => effDist_le_one θ j hu
  have hint_all := apMech_integrables M p θ j
  have hint_x : IntervalIntegrable (fun v => alloc M (apMech p) G v * θ.θ j v * M.f v) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hw_on : IntegrableOn (fun v => θ.θ j v * M.f v) (Ioc M.a 1) volume :=
      (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).1
    have hxm : AEStronglyMeasurable (alloc M (apMech p) G) (volume.restrict (Ioc M.a 1)) :=
      (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn M.ha1.le le_rfl).1.aestronglyMeasurable
    have heq : (fun v => alloc M (apMech p) G v * θ.θ j v * M.f v) =
        (fun v => alloc M (apMech p) G v * (θ.θ j v * M.f v)) := by ext v; ring
    rw [heq]
    refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hw0 : 0 ≤ θ.θ j v * M.f v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alloc_nonneg M (apMech p) G hG_nn hv.2),
      abs_of_nonneg hw0]
    exact mul_le_of_le_one_left hw0 (alloc_le_one M (apMech p) G hG_nn hG_le1 hv.2)
  constructor
  · unfold sellerRev
    apply mul_nonneg M.n_pos_real.le
    apply intervalIntegral.integral_nonneg M.ha1.le
    intro v hv
    have hp0 := (payment_apMech_bounds M p θ j ⟨M.ha0.trans hv.1, hv.2⟩).1
    exact mul_nonneg (mul_nonneg hp0 (θ.hnonneg j v)) (M.f_nonneg_Iic hv.2)
  · have hle_int : ∫ v in M.a..1, payment M (apMech p) G v * θ.θ j v * M.f v ≤
        ∫ v in M.a..1, alloc M (apMech p) G v * θ.θ j v * M.f v := by
      apply intervalIntegral.integral_mono_on M.ha1.le hint_all.2.2 hint_x
      intro v hv
      have hp := (payment_apMech_bounds M p θ j ⟨M.ha0.trans hv.1, hv.2⟩).2
      have hx0 := alloc_nonneg M (apMech p) G hG_nn hv.2
      have hwf : 0 ≤ θ.θ j v * M.f v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
      have h1 : payment M (apMech p) G v ≤ alloc M (apMech p) G v :=
        hp.trans (mul_le_of_le_one_left hx0 hv.2)
      have h2 := mul_le_mul_of_nonneg_right h1 hwf
      linarith only [h2, show payment M (apMech p) G v * θ.θ j v * M.f v =
        payment M (apMech p) G v * (θ.θ j v * M.f v) by ring,
        show alloc M (apMech p) G v * θ.θ j v * M.f v =
        alloc M (apMech p) G v * (θ.θ j v * M.f v) by ring]
    unfold sellerRev
    have hmul := mul_le_mul_of_nonneg_left hle_int M.n_pos_real.le
    rw [apMech_alloc_integral M p θ j] at hmul
    have hpow_nn : 0 ≤ (G p.r) ^ M.n := pow_nonneg (hG_nn p.r p.hr1) M.n
    linarith

lemma apRev_nonneg (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) :
    0 ≤ apRev M hm p₁ p₂ :=
  (sellerRev_apMech_bounds M p₁ (exists_duopoly_ap_isSR M hm p₁ p₂).choose 0).1

lemma apRev_le_one (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) :
    apRev M hm p₁ p₂ ≤ 1 :=
  (sellerRev_apMech_bounds M p₁ (exists_duopoly_ap_isSR M hm p₁ p₂).choose 0).2

/-- Rival seller's revenue in `(apMech p₁, apMech p₂)` under any `IsSR` continuation `θ` equals
`apRev M hm p₂ p₁`. -/
lemma apRev_swap_eq_sellerRev_rival (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ) :
    sellerRev M (apMech p₂) θ (rivalIdx M) = apRev M hm p₂ p₁ := by
  have hSR_sw := isSR_swapVisit M hm p₁ p₂ hSR
  rw [← apRev_eq_sellerRev M hm p₂ p₁ hSR_sw]
  unfold sellerRev
  apply congrArg (fun z => (M.n : ℝ) * z)
  apply intervalIntegral.integral_congr
  intro v _
  have hG : effDist M (swapVisit M hm θ) 0 = effDist M θ (rivalIdx M) :=
    funext (effDist_swapVisit_zero M hm θ)
  have hθ : (swapVisit M hm θ).θ 0 v = θ.θ (rivalIdx M) v := by simp [swapVisit]
  dsimp only; rw [hG, hθ]

/-- Exact accounting identity for any duopoly asking-price profile and any visit strategy `θ`:
`R₀ + R₁ + BS = W`. -/
lemma duopoly_ap_accounting_visit (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    (θ : VisitStrategy M) :
    sellerRev M (apMech p₁) θ 0 + sellerRev M (apMech p₂) θ (rivalIdx M) +
      aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ =
    totalWelfare M (duopolyAPProfile M hm p₁ p₂) θ := by
  have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_eq_zero_or_rivalIdx M hm j
  have hne : (0 : Fin M.m) ≠ rivalIdx M := (rivalIdx_ne_zero M).symm
  have hprof0 : duopolyAPProfile M hm p₁ p₂ 0 = apMech p₁ := by simp [duopolyAPProfile]
  have hprof1 : duopolyAPProfile M hm p₁ p₂ (rivalIdx M) = apMech p₂ := by
    simp [duopolyAPProfile, rivalIdx_ne_zero M]
  have hi0 := apMech_integrables M p₁ θ 0
  have hi1 := apMech_integrables M p₂ θ (rivalIdx M)
  unfold sellerRev aggBuyerSurplus totalWelfare
  rw [huniv, Finset.sum_pair hne]
  simp_rw [Finset.sum_pair hne, hprof0, hprof1]
  have hBS_split : ∫ v in M.a..1,
      (θ.θ 0 v * surplus M (apMech p₁) (effDist M θ 0) v +
        θ.θ (rivalIdx M) v * surplus M (apMech p₂) (effDist M θ (rivalIdx M)) v) * M.f v =
      (∫ v in M.a..1, θ.θ 0 v * surplus M (apMech p₁) (effDist M θ 0) v * M.f v) +
      (∫ v in M.a..1, θ.θ (rivalIdx M) v * surplus M (apMech p₂) (effDist M θ (rivalIdx M)) v * M.f v) := by
    have heq : (fun v => (θ.θ 0 v * surplus M (apMech p₁) (effDist M θ 0) v +
        θ.θ (rivalIdx M) v * surplus M (apMech p₂) (effDist M θ (rivalIdx M)) v) * M.f v) =
        (fun v => θ.θ 0 v * surplus M (apMech p₁) (effDist M θ 0) v * M.f v +
          θ.θ (rivalIdx M) v * surplus M (apMech p₂) (effDist M θ (rivalIdx M)) v * M.f v) := by
      ext v; ring
    rw [heq, intervalIntegral.integral_add hi0.2.1 hi1.2.1]
  have h0_eq : (∫ v in M.a..1, payment M (apMech p₁) (effDist M θ 0) v * θ.θ 0 v * M.f v) +
      (∫ v in M.a..1, θ.θ 0 v * surplus M (apMech p₁) (effDist M θ 0) v * M.f v) =
      ∫ v in M.a..1, v * alloc M (apMech p₁) (effDist M θ 0) v * θ.θ 0 v * M.f v := by
    rw [← intervalIntegral.integral_add hi0.2.2 hi0.2.1]
    apply intervalIntegral.integral_congr; intro v _; unfold payment; ring
  have h1_eq : (∫ v in M.a..1, payment M (apMech p₂) (effDist M θ (rivalIdx M)) v * θ.θ (rivalIdx M) v * M.f v) +
      (∫ v in M.a..1, θ.θ (rivalIdx M) v * surplus M (apMech p₂) (effDist M θ (rivalIdx M)) v * M.f v) =
      ∫ v in M.a..1, v * alloc M (apMech p₂) (effDist M θ (rivalIdx M)) v * θ.θ (rivalIdx M) v * M.f v := by
    rw [← intervalIntegral.integral_add hi1.2.2 hi1.2.1]
    apply intervalIntegral.integral_congr; intro v _; unfold payment; ring
  rw [hBS_split, mul_add]
  linarith [congrArg (fun x => (M.n : ℝ) * x) h0_eq, congrArg (fun x => (M.n : ℝ) * x) h1_eq]

/-- Under any `IsSR` continuation `θ` of `(apMech p₁, apMech p₂)`, aggregate buyer surplus equals
`n * ∫_{M.a}^1 max(s₀(v), s₁(v)) * f(v) dv`. -/
lemma aggBuyerSurplus_eq_max_surplus (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ) :
    aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ =
      (M.n : ℝ) * ∫ v in M.a..1,
        max (surplus M (apMech p₁) (effDist M θ 0) v)
            (surplus M (apMech p₂) (effDist M θ (rivalIdx M)) v) * M.f v := by
  unfold aggBuyerSurplus
  congr 1
  have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_eq_zero_or_rivalIdx M hm j
  have hne : (0 : Fin M.m) ≠ rivalIdx M := (rivalIdx_ne_zero M).symm
  have hprof0 : duopolyAPProfile M hm p₁ p₂ 0 = apMech p₁ := by simp [duopolyAPProfile]
  have hprof1 : duopolyAPProfile M hm p₁ p₂ (rivalIdx M) = apMech p₂ := by
    simp [duopolyAPProfile, rivalIdx_ne_zero M]
  apply intervalIntegral.integral_congr_ae
  unfold IsSR at hSR
  rw [ae_restrict_iff' measurableSet_Icc] at hSR
  filter_upwards [hSR] with v hv hmem
  rw [uIoc_of_le M.ha1.le] at hmem
  have hv_cc : v ∈ Icc M.a 1 := ⟨hmem.1.le, hmem.2⟩
  have hsr := hv hv_cc
  rw [huniv, Finset.sum_pair hne, hprof0, hprof1]
  have hsum := duopoly_theta_sum M hm θ hv_cc
  have h0nn := θ.hnonneg 0 v
  have h1nn := θ.hnonneg (rivalIdx M) v
  set s0 := surplus M (apMech p₁) (effDist M θ 0) v
  set s1 := surplus M (apMech p₂) (effDist M θ (rivalIdx M)) v
  congr 1
  rcases eq_or_lt_of_le h0nn with h0eq | h0pos
  · have h1eq : θ.θ (rivalIdx M) v = 1 := by linarith
    have hle : s0 ≤ s1 := by
      have h := hsr (rivalIdx M) 0 (by linarith)
      rwa [hprof0, hprof1] at h
    rw [← h0eq, h1eq, max_eq_right hle]; ring
  · rcases eq_or_lt_of_le h1nn with h1eq | h1pos
    · have h0eq : θ.θ 0 v = 1 := by linarith
      have hle : s1 ≤ s0 := by
        have h := hsr 0 (rivalIdx M) h0pos
        rwa [hprof0, hprof1] at h
      rw [← h1eq, h0eq, max_eq_left hle]; ring
    · have hle1 : s1 ≤ s0 := by
        have h := hsr 0 (rivalIdx M) h0pos; rwa [hprof0, hprof1] at h
      have hle2 : s0 ≤ s1 := by
        have h := hsr (rivalIdx M) 0 h1pos; rwa [hprof0, hprof1] at h
      have hseq : s0 = s1 := le_antisymm hle2 hle1
      rw [hseq, max_self, ← add_mul, hsum, one_mul]

/-- Nonnegativity of `aggBuyerSurplus` and upper bound `totalWelfare ≤ 2` for any duopoly asking-price
profile and visit strategy. -/
lemma aggBuyerSurplus_nonneg_and_totalWelfare_le_two (M : Market) (hm : M.m = 2)
    (p₁ p₂ : APParam) (θ : VisitStrategy M) :
    0 ≤ aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ ∧
    totalWelfare M (duopolyAPProfile M hm p₁ p₂) θ ≤ 2 := by
  have huniv : (Finset.univ : Finset (Fin M.m)) = {0, rivalIdx M} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_eq_zero_or_rivalIdx M hm j
  have hne : (0 : Fin M.m) ≠ rivalIdx M := (rivalIdx_ne_zero M).symm
  have hprof0 : duopolyAPProfile M hm p₁ p₂ 0 = apMech p₁ := by simp [duopolyAPProfile]
  have hprof1 : duopolyAPProfile M hm p₁ p₂ (rivalIdx M) = apMech p₂ := by
    simp [duopolyAPProfile, rivalIdx_ne_zero M]
  constructor
  · unfold aggBuyerSurplus
    apply mul_nonneg M.n_pos_real.le
    apply intervalIntegral.integral_nonneg M.ha1.le
    intro v hv
    apply mul_nonneg _ (M.f_nonneg_Iic hv.2)
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (θ.hnonneg j v)
    exact intervalIntegral.integral_nonneg (M.ha0.trans hv.1) fun u hu =>
      alloc_nonneg M _ (effDist M θ j) (fun t ht => effDist_nonneg θ j ht) (hu.2.trans hv.2)
  · have hWj : ∀ (p : APParam) (j : Fin M.m),
        (M.n : ℝ) * ∫ v in M.a..1, v * alloc M (apMech p) (effDist M θ j) v * θ.θ j v * M.f v ≤ 1 := by
      intro p j
      let G := effDist M θ j
      have hG_mono := vs_effDist_monotoneOn θ j
      have hG_nn : ∀ u ≤ 1, 0 ≤ G u := fun u hu => effDist_nonneg θ j hu
      have hG_le1 : ∀ u ≤ 1, G u ≤ 1 := fun u hu => effDist_le_one θ j hu
      have hi1 := (apMech_integrables M p θ j).1
      have hi2 : IntervalIntegrable (fun v => alloc M (apMech p) G v * θ.θ j v * M.f v) volume M.a 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
        have hw_on : IntegrableOn (fun v => θ.θ j v * M.f v) (Ioc M.a 1) volume :=
          (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).1
        have hxm : AEStronglyMeasurable (alloc M (apMech p) G) (volume.restrict (Ioc M.a 1)) :=
          (alloc_intervalIntegrable M (apMech p) G hG_mono hG_nn M.ha1.le le_rfl).1.aestronglyMeasurable
        have heq : (fun v => alloc M (apMech p) G v * θ.θ j v * M.f v) =
            (fun v => alloc M (apMech p) G v * (θ.θ j v * M.f v)) := by ext v; ring
        rw [heq]
        refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun v hv => ?_
        have hw0 : 0 ≤ θ.θ j v * M.f v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alloc_nonneg M (apMech p) G hG_nn hv.2),
          abs_of_nonneg hw0]
        exact mul_le_of_le_one_left hw0 (alloc_le_one M (apMech p) G hG_nn hG_le1 hv.2)
      have hle : ∫ v in M.a..1, v * alloc M (apMech p) G v * θ.θ j v * M.f v ≤
          ∫ v in M.a..1, alloc M (apMech p) G v * θ.θ j v * M.f v := by
        apply intervalIntegral.integral_mono_on M.ha1.le hi1 hi2
        intro v hv
        have hx0 := alloc_nonneg M (apMech p) G hG_nn hv.2
        have hwf : 0 ≤ θ.θ j v * M.f v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
        have h1 : v * alloc M (apMech p) G v ≤ alloc M (apMech p) G v := mul_le_of_le_one_left hx0 hv.2
        have h2 := mul_le_mul_of_nonneg_right h1 hwf
        linarith only [h2, show v * alloc M (apMech p) G v * θ.θ j v * M.f v =
          (v * alloc M (apMech p) G v) * (θ.θ j v * M.f v) by ring,
          show alloc M (apMech p) G v * θ.θ j v * M.f v =
          alloc M (apMech p) G v * (θ.θ j v * M.f v) by ring]
      have hmul := mul_le_mul_of_nonneg_left hle M.n_pos_real.le
      rw [apMech_alloc_integral M p θ j] at hmul
      linarith [pow_nonneg (hG_nn p.r p.hr1) M.n]
    unfold totalWelfare
    rw [huniv, Finset.sum_pair hne, hprof0, hprof1]
    linarith [hWj p₁ 0, hWj p₂ (rivalIdx M)]

/-- At `min p₁.r p₂.r = 1`, both `aggBuyerSurplus` and `totalWelfare` vanish for every continuation. -/
lemma duopoly_ap_bs_welfare_one (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    (hmin1 : min p₁.r p₂.r = 1) (θ : VisitStrategy M) :
    aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ = 0 ∧
    totalWelfare M (duopolyAPProfile M hm p₁ p₂) θ = 0 := by
  have hp1r : p₁.r = 1 := le_antisymm p₁.hr1 (by linarith [min_le_left p₁.r p₂.r])
  have hp2r : p₂.r = 1 := le_antisymm p₂.hr1 (by linarith [min_le_right p₁.r p₂.r])
  have hBS : aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ = 0 := by
    unfold aggBuyerSurplus
    have h0 : ∫ v in M.a..1,
        (∑ j : Fin M.m, θ.θ j v * surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v) * M.f v = 0 := by
      rw [intervalIntegral_congr_Ioo M.ha1.le (g := fun _ => (0 : ℝ)) (fun v hv => ?_),
        intervalIntegral.integral_zero]
      have hsum0 : ∑ j : Fin M.m, θ.θ j v * surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hsr : surplus M (duopolyAPProfile M hm p₁ p₂ j) (effDist M θ j) v = 0 := by
          apply surplus_zero_of_le_r M _ _ (M.ha0.trans hv.1.le)
          rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl
          · simp [duopolyAPProfile, apMech_r, hp1r, hv.2.le]
          · simp [duopolyAPProfile, rivalIdx_ne_zero M, apMech_r, hp2r, hv.2.le]
        rw [hsr, mul_zero]
      rw [hsum0, zero_mul]
    rw [h0, mul_zero]
  have hR0 : sellerRev M (apMech p₁) θ 0 = 0 := by
    simpa [duopolyAPProfile] using duopoly_ap_rev_one M hm p₁ p₂ hmin1 θ 0
  have hR1 : sellerRev M (apMech p₂) θ (rivalIdx M) = 0 := by
    simpa [duopolyAPProfile, rivalIdx_ne_zero M] using duopoly_ap_rev_one M hm p₁ p₂ hmin1 θ (rivalIdx M)
  have hacc := duopoly_ap_accounting_visit M hm p₁ p₂ θ
  exact ⟨hBS, by linarith⟩

/-- Unique continuation aggregate buyer surplus `apBS M hm p₁ p₂` in the duopoly asking-price game. -/
noncomputable def apBS (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) : ℝ :=
  aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) (exists_duopoly_ap_isSR M hm p₁ p₂).choose

/-- Unique continuation total welfare `apWelfare M hm p₁ p₂` in the duopoly asking-price game. -/
noncomputable def apWelfare (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) : ℝ :=
  totalWelfare M (duopolyAPProfile M hm p₁ p₂) (exists_duopoly_ap_isSR M hm p₁ p₂).choose

/-- Any two `IsSR` continuations of `(apMech p₁, apMech p₂)` induce the same `aggBuyerSurplus`. -/
lemma aggBuyerSurplus_ap_eq (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ)
    (hSR' : IsSR M (duopolyAPProfile M hm p₁ p₂) θ') :
    aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ =
      aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ' := by
  rcases lt_or_ge (min p₁.r p₂.r) 1 with hlt | hge
  · have hu := (thm_duopoly_ap_unique M hm p₁ p₂ hSR' hSR hlt).2.2.2.2.2.1
    rw [aggBuyerSurplus_eq_max_surplus M hm p₁ p₂ hSR,
        aggBuyerSurplus_eq_max_surplus M hm p₁ p₂ hSR']
    apply congrArg (fun z => (M.n : ℝ) * z)
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le M.ha1.le] at hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hv.1, hv.2⟩
    have h0 := (hu 0 v hv01).1
    have h1 := (hu (rivalIdx M) v hv01).1
    simp only [duopolyAPProfile, ite_true,
      ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))] at h0 h1
    dsimp only; rw [h0, h1]
  · have hmin1 : min p₁.r p₂.r = 1 := le_antisymm ((min_le_left _ _).trans p₁.hr1) hge
    rw [(duopoly_ap_bs_welfare_one M hm p₁ p₂ hmin1 θ).1,
        (duopoly_ap_bs_welfare_one M hm p₁ p₂ hmin1 θ').1]

/-- Every `IsSR` continuation `θ` of `(apMech p₁, apMech p₂)` induces the same `aggBuyerSurplus`. -/
theorem apBS_eq_aggBuyerSurplus (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ) :
    aggBuyerSurplus M (duopolyAPProfile M hm p₁ p₂) θ = apBS M hm p₁ p₂ :=
  aggBuyerSurplus_ap_eq M hm p₁ p₂ hSR (exists_duopoly_ap_isSR M hm p₁ p₂).choose_spec

/-- Exact accounting identity for `apRev`, `apBS`, and `apWelfare`. -/
theorem apRev_add_apRev_add_apBS (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) :
    apRev M hm p₁ p₂ + apRev M hm p₂ p₁ + apBS M hm p₁ p₂ = apWelfare M hm p₁ p₂ := by
  let θ := (exists_duopoly_ap_isSR M hm p₁ p₂).choose
  have hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ :=
    (exists_duopoly_ap_isSR M hm p₁ p₂).choose_spec
  rw [← apRev_eq_sellerRev M hm p₁ p₂ hSR,
      ← apRev_swap_eq_sellerRev_rival M hm p₁ p₂ hSR]
  exact duopoly_ap_accounting_visit M hm p₁ p₂ θ

/-- Every `IsSR` continuation `θ` of `(apMech p₁, apMech p₂)` induces the same `totalWelfare`. -/
theorem apWelfare_eq_totalWelfare (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ) :
    totalWelfare M (duopolyAPProfile M hm p₁ p₂) θ = apWelfare M hm p₁ p₂ := by
  rw [← duopoly_ap_accounting_visit M hm p₁ p₂ θ,
      apRev_eq_sellerRev M hm p₁ p₂ hSR,
      apRev_swap_eq_sellerRev_rival M hm p₁ p₂ hSR,
      apBS_eq_aggBuyerSurplus M hm p₁ p₂ hSR,
      apRev_add_apRev_add_apBS]

lemma apBS_nonneg (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) :
    0 ≤ apBS M hm p₁ p₂ :=
  (aggBuyerSurplus_nonneg_and_totalWelfare_le_two M hm p₁ p₂ _).1

lemma apWelfare_le_two (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam) :
    apWelfare M hm p₁ p₂ ≤ 2 :=
  (aggBuyerSurplus_nonneg_and_totalWelfare_le_two M hm p₁ p₂ _).2

/-! #### Joint Continuity of `apBS` and `apWelfare` -/

private lemma mln_abs_pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (k : ℕ) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [hrew]
    calc |x * (x ^ k - y ^ k) + (x - y) * y ^ k|
        ≤ |x * (x ^ k - y ^ k)| + |(x - y) * y ^ k| := abs_add_le _ _
      _ = |x| * |x ^ k - y ^ k| + |x - y| * |y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((k : ℝ) * |x - y|) + |x - y| * 1 := by
          have h1 : |x| * |x ^ k - y ^ k| ≤ 1 * ((k : ℝ) * |x - y|) :=
            mul_le_mul (by rwa [abs_of_nonneg hx0]) ih (abs_nonneg _) zero_le_one
          have h2 : |x - y| * |y ^ k| ≤ |x - y| * 1 :=
            mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (pow_nonneg hy0 k)]; exact pow_le_one₀ hy0 hy1) (abs_nonneg _)
          linarith
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

private lemma mln_tendsto_extendUnitI_eval_joint {Gs : ℕ → C(UnitI, ℝ)} {G₀ : C(UnitI, ℝ)}
    {vs : ℕ → ℝ} {v₀ : ℝ}
    (hG : Tendsto Gs atTop (𝓝 G₀)) (hv : Tendsto vs atTop (𝓝 v₀)) :
    Tendsto (fun k => extendUnitI (Gs k) (vs k)) atTop (𝓝 (extendUnitI G₀ v₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp hG (ε / 2) (by linarith)
  have h2 := Metric.tendsto_nhds.mp (((extendUnitI_continuous G₀).tendsto v₀).comp hv) (ε / 2) (by linarith)
  filter_upwards [h1, h2] with k hk1 hk2
  have htri := dist_triangle (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) (extendUnitI G₀ v₀)
  have hstep : dist (extendUnitI (Gs k) (vs k)) (extendUnitI G₀ (vs k)) ≤ dist (Gs k) G₀ := by
    rw [Real.dist_eq]; exact extendUnitI_dist_le (Gs k) G₀ (vs k)
  dsimp only [Function.comp_apply] at hk2
  linarith

private lemma mln_surplus_apMech_unified (M : Market) (p : APParam) {G : ℝ → ℝ}
    (hmono : MonotoneOn G (Iic 1)) (hnn : ∀ v ≤ 1, 0 ≤ G v) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    surplus M (apMech p) G v =
      max 0 (min v p.β - p.r) * poolAvg M.n (G p.r) (G p.β) +
        ∫ t in (min v p.β)..v, (G t) ^ (M.n - 1) := by
  rcases le_or_gt v p.r with hvr | hrv
  · rw [surplus_zero_of_le_r M (apMech p) G hv.1 (by rw [apMech_r]; exact hvr)]
    have hmin : min v p.β = v := min_eq_left (hvr.trans p.hrβ)
    rw [hmin, max_eq_left (by linarith), zero_mul, intervalIntegral.integral_same, add_zero]
  · rcases le_or_gt v p.β with hvβ | hβv
    · rw [surplus_apMech_in_pool M p G hmono hnn hrv.le hvβ, min_eq_left hvβ,
          max_eq_right (by linarith), intervalIntegral.integral_same, add_zero]
    · rw [surplus_apMech_ge_β M p G hmono hnn hβv.le hv.2, min_eq_right hβv.le,
          max_eq_right (sub_nonneg.mpr p.hrβ)]

private lemma mln_tendsto_surplus_apMech_unif (M : Market) {ps : ℕ → APParam} {p₀ : APParam}
    {Gs : ℕ → C(UnitI, ℝ)} {G₀ : C(UnitI, ℝ)}
    (hp : Tendsto ps atTop (𝓝 p₀))
    (hGs : ∀ k, Gs k ∈ EffDistSet M) (hG₀ : G₀ ∈ EffDistSet M)
    (hG : Tendsto Gs atTop (𝓝 G₀)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1,
      |surplus M (apMech (ps k)) (extendUnitI (Gs k)) v -
        surplus M (apMech p₀) (extendUnitI G₀) v| < ε := by
  have hmono : ∀ {G : C(UnitI, ℝ)}, G ∈ EffDistSet M → MonotoneOn (extendUnitI G) (Iic 1) := by
    intro G hG' u hu v hv huv
    have hclamp0 : ∀ x ≤ (0 : ℝ), extendUnitI G x = G ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := fun x hx => by
      unfold extendUnitI; congr 1; ext; dsimp only
      rw [min_eq_left (hx.trans zero_le_one), max_eq_left hx]
    rcases le_total u 0 with hu0 | hu0
    · rcases le_total v 0 with hv0 | hv0
      · rw [hclamp0 u hu0, hclamp0 v hv0]
      · rw [hclamp0 u hu0, extendUnitI_eq ⟨hv0, hv⟩]
        linarith [(hG'.2 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ⟨v, ⟨hv0, hv⟩⟩ hv0).1]
    · rw [extendUnitI_eq ⟨hu0, hu⟩, extendUnitI_eq ⟨hu0.trans huv, hv⟩]
      linarith [(hG'.2 ⟨u, ⟨hu0, hu⟩⟩ ⟨v, ⟨hu0.trans huv, hv⟩⟩ huv).1]
  have hnn : ∀ {G : C(UnitI, ℝ)}, G ∈ EffDistSet M → ∀ v ≤ 1, 0 ≤ extendUnitI G v := by
    intro G hG' v hv
    rcases le_total v 0 with hv0 | hv0
    · have h0 : extendUnitI G v = extendUnitI G 0 := by
        unfold extendUnitI; congr 1; ext; dsimp only
        rw [min_eq_left (hv0.trans zero_le_one), max_eq_left hv0, min_eq_left zero_le_one, max_self]
      rw [h0]; exact (M.F_mem_Icc_Iic zero_le_one).1.trans (extendUnitI_mem_Icc hG' ⟨le_rfl, zero_le_one⟩).1
    · exact (M.F_mem_Icc_Iic hv).1.trans (extendUnitI_mem_Icc hG' ⟨hv0, hv⟩).1
  have hr : Tendsto (fun k => (ps k).r) atTop (𝓝 p₀.r) := (APParam.continuous_r.tendsto p₀).comp hp
  have hβ : Tendsto (fun k => (ps k).β) atTop (𝓝 p₀.β) := (APParam.continuous_β.tendsto p₀).comp hp
  have hGr := mln_tendsto_extendUnitI_eval_joint hG hr
  have hGβ := mln_tendsto_extendUnitI_eval_joint hG hβ
  have hxbar : Tendsto (fun k => poolAvg M.n (extendUnitI (Gs k) (ps k).r) (extendUnitI (Gs k) (ps k).β))
      atTop (𝓝 (poolAvg M.n (extendUnitI G₀ p₀.r) (extendUnitI G₀ p₀.β))) :=
    ((continuous_poolAvg M.n (by have := M.hn; omega)).tendsto _).comp (hGr.prodMk_nhds hGβ)
  intro ε hε
  have hN1 := Metric.tendsto_nhds.mp hr (ε / 5) (by linarith)
  have hN2 := Metric.tendsto_nhds.mp hβ (ε / 5) (by linarith)
  have hN3 := Metric.tendsto_nhds.mp hxbar (ε / 5) (by linarith)
  have hN4 := Metric.tendsto_nhds.mp hG (ε / (5 * (M.n : ℝ))) (div_pos hε (by have := M.n_pos_real; positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hN1.and hN2).and (hN3.and hN4))
  refine ⟨N, fun k hk v hv => ?_⟩
  obtain ⟨⟨hkr, hkβ⟩, ⟨hkx, hkG⟩⟩ := hN k hk
  rw [Real.dist_eq] at hkr hkβ hkx
  rw [mln_surplus_apMech_unified M (ps k) (hmono (hGs k)) (hnn (hGs k)) hv,
      mln_surplus_apMech_unified M p₀ (hmono hG₀) (hnn hG₀) hv]
  set A1 := max 0 (min v (ps k).β - (ps k).r)
  set A0 := max 0 (min v p₀.β - p₀.r)
  set X1 := poolAvg M.n (extendUnitI (Gs k) (ps k).r) (extendUnitI (Gs k) (ps k).β)
  set X0 := poolAvg M.n (extendUnitI G₀ p₀.r) (extendUnitI G₀ p₀.β)
  have hA1_le : |A1| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [min_le_left v (ps k).β, (ps k).hr0, hv.2])
  have hX0_le : |X0| ≤ 1 := by
    have hr0 := extendUnitI_mem_Icc hG₀ ⟨p₀.hr0, p₀.hr1⟩
    have hβ0 := extendUnitI_mem_Icc hG₀ ⟨p₀.hβ0, p₀.hβ1⟩
    have hnn0 := poolAvg_nonneg M.hn ((M.F_mem_Icc_Iic p₀.hr1).1.trans hr0.1)
      ((M.F_mem_Icc_Iic p₀.hβ1).1.trans hβ0.1)
    have hle0 := poolAvg_le_one M.hn ((M.F_mem_Icc_Iic p₀.hr1).1.trans hr0.1) hr0.2
      ((M.F_mem_Icc_Iic p₀.hβ1).1.trans hβ0.1) hβ0.2
    rw [abs_of_nonneg hnn0]; exact hle0
  have hmin_diff : |min v (ps k).β - min v p₀.β| ≤ |(ps k).β - p₀.β| := by
    rw [abs_le]
    rcases le_total v (ps k).β with h1 | h1 <;> rcases le_total v p₀.β with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self ((ps k).β - p₀.β), neg_le_abs ((ps k).β - p₀.β)]
  have hA_diff : |A1 - A0| ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| := by
    have hmax_diff : |A1 - A0| ≤ |(min v (ps k).β - (ps k).r) - (min v p₀.β - p₀.r)| := by
      set x := min v (ps k).β - (ps k).r
      set y := min v p₀.β - p₀.r
      change |max 0 x - max 0 y| ≤ |x - y|
      rw [abs_le]
      rcases le_total (0 : ℝ) x with h1 | h1 <;> rcases le_total (0 : ℝ) y with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, h1, h2] <;>
        constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    calc |A1 - A0| ≤ |(min v (ps k).β - min v p₀.β) - ((ps k).r - p₀.r)| := by
          simpa [sub_sub_sub_comm] using hmax_diff
      _ ≤ |min v (ps k).β - min v p₀.β| + |(ps k).r - p₀.r| := abs_sub _ _
      _ ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| := by linarith
  have hterm1 : |A1 * X1 - A0 * X0| ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| + |X1 - X0| := by
    have hrew : A1 * X1 - A0 * X0 = A1 * (X1 - X0) + (A1 - A0) * X0 := by ring
    rw [hrew]
    calc |A1 * (X1 - X0) + (A1 - A0) * X0|
        ≤ |A1 * (X1 - X0)| + |(A1 - A0) * X0| := abs_add_le _ _
      _ = |A1| * |X1 - X0| + |A1 - A0| * |X0| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |X1 - X0| + |A1 - A0| * 1 := by
          linarith [mul_le_mul_of_nonneg_right hA1_le (abs_nonneg (X1 - X0)),
                    mul_le_mul_of_nonneg_left hX0_le (abs_nonneg (A1 - A0))]
      _ ≤ |(ps k).β - p₀.β| + |(ps k).r - p₀.r| + |X1 - X0| := by linarith
  have hterm2 : |(∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
      (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))| ≤
      |(ps k).β - p₀.β| + (M.n : ℝ) * dist (Gs k) G₀ := by
    have hc1 : Continuous (fun t => (extendUnitI (Gs k) t) ^ (M.n - 1)) :=
      (extendUnitI_continuous (Gs k)).pow _
    have hc0 : Continuous (fun t => (extendUnitI G₀ t) ^ (M.n - 1)) :=
      (extendUnitI_continuous G₀).pow _
    have hsplit : (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) =
        (∫ t in (min v (ps k).β)..(min v p₀.β), (extendUnitI (Gs k) t) ^ (M.n - 1)) +
        (∫ t in (min v p₀.β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc1.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)).symm
    have hsub_i : (∫ t in (min v p₀.β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
        (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1)) =
        ∫ t in (min v p₀.β)..v, ((extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1)) :=
      (intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc0.intervalIntegrable _ _)).symm
    have hrew : (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
        (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1)) =
        (∫ t in (min v (ps k).β)..(min v p₀.β), (extendUnitI (Gs k) t) ^ (M.n - 1)) +
        (∫ t in (min v p₀.β)..v, ((extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1))) := by
      rw [hsplit, ← hsub_i]; ring
    rw [hrew]
    have h1 : |∫ t in (min v (ps k).β)..(min v p₀.β), (extendUnitI (Gs k) t) ^ (M.n - 1)| ≤
        |(ps k).β - p₀.β| := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := min v (ps k).β) (b := min v p₀.β) (f := fun t => (extendUnitI (Gs k) t) ^ (M.n - 1))
        (fun t ht => by
          rw [Real.norm_eq_abs]
          have ht01 : t ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_eq_union] at ht
            rcases ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ⟨(le_min hv.1 (ps k).hβ0).trans h1'.le, h2'.trans ((min_le_left _ _).trans hv.2)⟩
            · exact ⟨(le_min hv.1 p₀.hβ0).trans h1'.le, h2'.trans ((min_le_left _ _).trans hv.2)⟩
          have hm := extendUnitI_mem_Icc (hGs k) ht01
          have h0 := (M.F_mem_Icc_Iic ht01.2).1.trans hm.1
          rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_le_one₀ h0 hm.2)
      rw [Real.norm_eq_abs, one_mul, abs_sub_comm] at hbd
      exact hbd.trans hmin_diff
    have h2 : |∫ t in (min v p₀.β)..v,
        ((extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1))| ≤
        (M.n : ℝ) * dist (Gs k) G₀ := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (M.n : ℝ) * dist (Gs k) G₀) (a := min v p₀.β) (b := v)
        (f := fun t => (extendUnitI (Gs k) t) ^ (M.n - 1) - (extendUnitI G₀ t) ^ (M.n - 1))
        (fun t ht => by
          rw [Real.norm_eq_abs]
          rw [Set.uIoc_of_le (min_le_left v p₀.β)] at ht
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨(le_min hv.1 p₀.hβ0).trans ht.1.le, ht.2.trans hv.2⟩
          have hm1 := extendUnitI_mem_Icc (hGs k) ht01
          have hm0 := extendUnitI_mem_Icc hG₀ ht01
          have hx0 := (M.F_mem_Icc_Iic ht01.2).1.trans hm1.1
          have hy0 := (M.F_mem_Icc_Iic ht01.2).1.trans hm0.1
          have hp := mln_abs_pow_sub_pow_le hx0 hm1.2 hy0 hm0.2 (M.n - 1)
          have hcast : ((M.n - 1 : ℕ) : ℝ) ≤ (M.n : ℝ) := by
            have := M.hn; exact_mod_cast Nat.sub_le M.n 1
          have hd : |extendUnitI (Gs k) t - extendUnitI G₀ t| ≤ dist (Gs k) G₀ := by
            simpa only [Real.dist_eq] using extendUnitI_dist_le (Gs k) G₀ t
          exact hp.trans (mul_le_mul hcast hd (abs_nonneg _) M.n_pos_real.le))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left v p₀.β))] at hbd
      have hlen : v - min v p₀.β ≤ 1 := by linarith [hv.2, le_min hv.1 p₀.hβ0]
      calc _ ≤ (M.n : ℝ) * dist (Gs k) G₀ * (v - min v p₀.β) := hbd
        _ ≤ (M.n : ℝ) * dist (Gs k) G₀ * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (M.n : ℝ) * dist (Gs k) G₀ := mul_one _
    exact (abs_add_le _ _).trans (by linarith)
  have hcomb : |A1 * X1 + (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
      (A0 * X0 + (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1)))| ≤
      |A1 * X1 - A0 * X0| +
        |(∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
         (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))| := by
    have hrew : A1 * X1 + (∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
        (A0 * X0 + (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))) =
        (A1 * X1 - A0 * X0) + ((∫ t in (min v (ps k).β)..v, (extendUnitI (Gs k) t) ^ (M.n - 1)) -
          (∫ t in (min v p₀.β)..v, (extendUnitI G₀ t) ^ (M.n - 1))) := by ring
    rw [hrew]; exact abs_add_le _ _
  have hGmul : (M.n : ℝ) * dist (Gs k) G₀ < ε / 5 := by
    have := mul_lt_mul_of_pos_left hkG M.n_pos_real
    have hsimp : (M.n : ℝ) * (ε / (5 * (M.n : ℝ))) = ε / 5 := by field_simp [M.n_pos_real.ne']
    linarith
  linarith

private lemma mln_surplus_effDistToC_eq (M : Market) (p : APParam) (θ : VisitStrategy M)
    (j : Fin M.m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    surplus M (apMech p) (effDist M θ j) v =
      surplus M (apMech p) (extendUnitI (effDistToC M θ j)) v := by
  unfold surplus
  apply intervalIntegral.integral_congr
  intro u hu; rw [uIcc_of_le hv.1] at hu
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hv.2⟩
  have heq_f : ∀ w ∈ Icc (0 : ℝ) 1, extendUnitI (effDistToC M θ j) w = effDist M θ j w := by
    intro w hw; rw [extendUnitI_eq hw]; rfl
  rcases lt_trichotomy u p.r with hlt | rfl | hgt
  · rw [alloc_apMech_lt_r M p _ hlt, alloc_apMech_lt_r M p _ hlt]
  · rw [alloc_apMech_at_r, alloc_apMech_at_r, heq_f p.r ⟨p.hr0, p.hr1⟩]
  · rcases lt_or_ge u p.β with hltβ | hgeβ
    · rw [alloc_apMech_in_pool M p _ hgt hltβ, alloc_apMech_in_pool M p _ hgt hltβ,
          heq_f p.r ⟨p.hr0, p.hr1⟩, heq_f p.β ⟨p.hβ0, p.hβ1⟩]
    · rw [alloc_apMech_ge_β M p _ hgeβ, alloc_apMech_ge_β M p _ hgeβ, heq_f u hu01]

private lemma mln_isSR_of_effDist_limit (M : Market) (hm : M.m = 2)
    {p₁s p₂s : ℕ → APParam} {p₁ p₂ : APParam}
    {θs : ℕ → VisitStrategy M} {G₀ : C(UnitI, ℝ)} {θstar : VisitStrategy M}
    (hp1 : Tendsto p₁s atTop (𝓝 p₁)) (hp2 : Tendsto p₂s atTop (𝓝 p₂))
    (hSRs : ∀ k, IsSR M (duopolyAPProfile M hm (p₁s k) (p₂s k)) (θs k))
    (hG₀ : G₀ ∈ EffDistSet M)
    (hG_lim : Tendsto (fun k => effDistToC M (θs k) 0) atTop (𝓝 G₀))
    (hθstar : ∀ v ∈ Icc (0 : ℝ) 1, effDist M θstar 0 v = extendUnitI G₀ v) :
    IsSR M (duopolyAPProfile M hm p₁ p₂) θstar ∧
    Tendsto (fun k => effDistToC M (θs k) (rivalIdx M)) atTop
      (𝓝 (effDistToC M θstar (rivalIdx M))) := by
  have hGstar0 : effDistToC M θstar 0 = G₀ := by
    ext ⟨v, hv⟩; change effDist M θstar 0 v = G₀ ⟨v, hv⟩
    rw [hθstar v hv, extendUnitI_eq hv]
  have hGstar_rival_lim : Tendsto (fun k => effDistToC M (θs k) (rivalIdx M)) atTop
      (𝓝 (effDistToC M θstar (rivalIdx M))) := by
    rw [Metric.tendsto_nhds] at hG_lim ⊢
    intro ε hε
    filter_upwards [hG_lim ε hε] with k hk
    have hdist_eq : dist (effDistToC M (θs k) (rivalIdx M)) (effDistToC M θstar (rivalIdx M)) =
        dist (effDistToC M (θs k) 0) G₀ := by
      rw [← hGstar0, ContinuousMap.dist_eq_iSup, ContinuousMap.dist_eq_iSup]
      congr 1; ext ⟨v, hv⟩
      change |effDist M (θs k) (rivalIdx M) v - effDist M θstar (rivalIdx M) v| =
        |effDist M (θs k) 0 v - effDist M θstar 0 v|
      have s1 := duopoly_effDist_sum M hm (θs k) hv.2
      have s2 := duopoly_effDist_sum M hm θstar hv.2
      have hrew : effDist M (θs k) (rivalIdx M) v - effDist M θstar (rivalIdx M) v =
          -(effDist M (θs k) 0 v - effDist M θstar 0 v) := by linarith
      rw [hrew, abs_neg]
    rwa [hdist_eq]
  have hσ_unif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ v ∈ Icc (0 : ℝ) 1,
      |apSigma M (p₁s k) (p₂s k) (θs k) v - apSigma M p₁ p₂ θstar v| < ε := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := mln_tendsto_surplus_apMech_unif M hp1
      (fun k => effDistToC_mem M (θs k) 0) hG₀ hG_lim (ε / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := mln_tendsto_surplus_apMech_unif M hp2
      (fun k => effDistToC_mem M (θs k) (rivalIdx M))
      (effDistToC_mem M θstar (rivalIdx M)) hGstar_rival_lim (ε / 2) (by linarith)
    refine ⟨max N1 N2, fun k hk v hv => ?_⟩
    have h1 := hN1 k (le_trans (le_max_left _ _) hk) v hv
    have h2 := hN2 k (le_trans (le_max_right _ _) hk) v hv
    rw [← mln_surplus_effDistToC_eq M (p₁s k) (θs k) 0 hv, ← hGstar0,
        ← mln_surplus_effDistToC_eq M p₁ θstar 0 hv] at h1
    rw [← mln_surplus_effDistToC_eq M (p₂s k) (θs k) (rivalIdx M) hv,
        ← mln_surplus_effDistToC_eq M p₂ θstar (rivalIdx M) hv] at h2
    unfold apSigma
    have hrew : (surplus M (apMech (p₁s k)) (effDist M (θs k) 0) v -
          surplus M (apMech (p₂s k)) (effDist M (θs k) (rivalIdx M)) v) -
        (surplus M (apMech p₁) (effDist M θstar 0) v -
          surplus M (apMech p₂) (effDist M θstar (rivalIdx M)) v) =
        (surplus M (apMech (p₁s k)) (effDist M (θs k) 0) v -
          surplus M (apMech p₁) (effDist M θstar 0) v) -
        (surplus M (apMech (p₂s k)) (effDist M (θs k) (rivalIdx M)) v -
          surplus M (apMech p₂) (effDist M θstar (rivalIdx M)) v) := by ring
    rw [hrew]; exact (abs_sub _ _).trans_lt (by linarith)
  let GoodNeg : ℚ × ℚ → Prop := fun ab =>
    M.a < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < 1 ∧
      ∀ v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ), apSigma M p₁ p₂ θstar v < 0
  let GoodPos : ℚ × ℚ → Prop := fun ab =>
    M.a < (ab.1 : ℝ) ∧ (ab.1 : ℝ) < (ab.2 : ℝ) ∧ (ab.2 : ℝ) < 1 ∧
      ∀ v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ), 0 < apSigma M p₁ p₂ θstar v
  have hae_neg_ab : ∀ ab : ℚ × ℚ, GoodNeg ab →
      ∀ᵐ v ∂volume, v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ 0 v = 0 := by
    intro ab ⟨ha_gt, hab_lt, hb_lt, hneg⟩
    have hcont : ContinuousOn (apSigma M p₁ p₂ θstar) (Icc (ab.1 : ℝ) (ab.2 : ℝ)) :=
      (apSigma_continuousOn M p₁ p₂ θstar).mono (fun _ hv => hv.2.trans hb_lt.le)
    obtain ⟨vm, hvm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(ab.1 : ℝ), left_mem_Icc.mpr hab_lt.le⟩ hcont
    set δ := -apSigma M p₁ p₂ θstar vm
    have hδ : 0 < δ := by dsimp [δ]; linarith [hneg vm hvm]
    obtain ⟨N, hN⟩ := hσ_unif (δ / 2) (by linarith)
    have hconst_k : ∀ k ≥ N, effDist M (θs k) 0 (ab.2 : ℝ) = effDist M (θs k) 0 (ab.1 : ℝ) := by
      intro k hk
      apply duopoly_ap_effDist_const_of_sigma_neg M hm (p₁s k) (p₂s k) (hSRs k) hab_lt.le hb_lt.le
      intro t ht
      have h1 := hN k hk t ⟨M.ha0.trans (ha_gt.le.trans ht.1.le), ht.2.le.trans hb_lt.le⟩
      have h2 : apSigma M p₁ p₂ θstar t ≤ apSigma M p₁ p₂ θstar vm := hmax ⟨ht.1.le, ht.2.le⟩
      dsimp [δ] at h1; linarith [(abs_lt.mp h1).2]
    have heval : ∀ (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun k => effDist M (θs k) 0 v) atTop (𝓝 (effDist M θstar 0 v)) := by
      intro v hv
      have h := mln_tendsto_extendUnitI_eval_joint hG_lim (tendsto_const_nhds (x := v))
      rw [← hθstar v hv] at h
      exact h.congr fun k => by rw [extendUnitI_eq hv]; rfl
    have heq_star : effDist M θstar 0 (ab.2 : ℝ) = effDist M θstar 0 (ab.1 : ℝ) :=
      tendsto_nhds_unique (heval _ ⟨M.ha0.trans (ha_gt.trans hab_lt).le, hb_lt.le⟩)
        ((heval _ ⟨M.ha0.trans ha_gt.le, (hab_lt.trans hb_lt).le⟩).congr'
          (Filter.eventually_atTop.mpr ⟨N, fun k hk => (hconst_k k hk).symm⟩))
    have hint0 : ∫ v in Icc (ab.1 : ℝ) (ab.2 : ℝ), θstar.θ 0 v * M.f v = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_lt.le,
          ← effDist_sub θstar 0 (hab_lt.trans hb_lt).le hb_lt.le, heq_star, sub_self]
    have hnn_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))), 0 ≤ θstar.θ 0 v * M.f v := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun v hv =>
        mul_nonneg (θstar.hnonneg 0 v) (M.f_nonneg_Iic (hv.2.trans hb_lt.le))
    have hint_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hab_lt.le).mp
      (θstar.mul_f_intervalIntegrable 0 (hab_lt.trans hb_lt).le hb_lt.le)
    have hzero_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))), θstar.θ 0 v * M.f v = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_on).mp hint0
    rw [ae_restrict_iff' measurableSet_Icc] at hzero_ae
    filter_upwards [hzero_ae] with v hv hvmem
    exact (mul_eq_zero.mp (hv hvmem)).resolve_right
      (M.hf_pos v ⟨ha_gt.le.trans hvmem.1, hvmem.2.trans hb_lt.le⟩).ne'
  have hae_pos_ab : ∀ ab : ℚ × ℚ, GoodPos ab →
      ∀ᵐ v ∂volume, v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ (rivalIdx M) v = 0 := by
    intro ab ⟨ha_gt, hab_lt, hb_lt, hpos⟩
    have hcont : ContinuousOn (apSigma M p₁ p₂ θstar) (Icc (ab.1 : ℝ) (ab.2 : ℝ)) :=
      (apSigma_continuousOn M p₁ p₂ θstar).mono (fun _ hv => hv.2.trans hb_lt.le)
    obtain ⟨vm, hvm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(ab.1 : ℝ), left_mem_Icc.mpr hab_lt.le⟩ hcont
    set δ := apSigma M p₁ p₂ θstar vm
    have hδ : 0 < δ := hpos vm hvm
    obtain ⟨N, hN⟩ := hσ_unif (δ / 2) (by linarith)
    have hconst_k : ∀ k ≥ N,
        effDist M (θs k) (rivalIdx M) (ab.2 : ℝ) = effDist M (θs k) (rivalIdx M) (ab.1 : ℝ) := by
      intro k hk
      have hfull := duopoly_ap_effDist_full_of_sigma_pos M hm (p₁s k) (p₂s k) (hSRs k) hab_lt.le hb_lt.le
        (fun t ht => by
          have h1 := hN k hk t ⟨M.ha0.trans (ha_gt.le.trans ht.1.le), ht.2.le.trans hb_lt.le⟩
          have h2 : apSigma M p₁ p₂ θstar vm ≤ apSigma M p₁ p₂ θstar t := hmin ⟨ht.1.le, ht.2.le⟩
          dsimp [δ] at h1; linarith [(abs_lt.mp h1).1])
      have s1 := duopoly_effDist_sum M hm (θs k) (hab_lt.trans hb_lt).le
      have s2 := duopoly_effDist_sum M hm (θs k) hb_lt.le
      linarith
    have heval : ∀ (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun k => effDist M (θs k) (rivalIdx M) v) atTop (𝓝 (effDist M θstar (rivalIdx M) v)) := by
      intro v hv
      have h := mln_tendsto_extendUnitI_eval_joint hGstar_rival_lim (tendsto_const_nhds (x := v))
      have h0 : extendUnitI (effDistToC M θstar (rivalIdx M)) v = effDist M θstar (rivalIdx M) v := by
        rw [extendUnitI_eq hv]; rfl
      rw [h0] at h
      exact h.congr fun k => by rw [extendUnitI_eq hv]; rfl
    have heq_star : effDist M θstar (rivalIdx M) (ab.2 : ℝ) = effDist M θstar (rivalIdx M) (ab.1 : ℝ) :=
      tendsto_nhds_unique (heval _ ⟨M.ha0.trans (ha_gt.trans hab_lt).le, hb_lt.le⟩)
        ((heval _ ⟨M.ha0.trans ha_gt.le, (hab_lt.trans hb_lt).le⟩).congr'
          (Filter.eventually_atTop.mpr ⟨N, fun k hk => (hconst_k k hk).symm⟩))
    have hint0 : ∫ v in Icc (ab.1 : ℝ) (ab.2 : ℝ), θstar.θ (rivalIdx M) v * M.f v = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_lt.le,
          ← effDist_sub θstar (rivalIdx M) (hab_lt.trans hb_lt).le hb_lt.le, heq_star, sub_self]
    have hnn_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))),
        0 ≤ θstar.θ (rivalIdx M) v * M.f v := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun v hv =>
        mul_nonneg (θstar.hnonneg (rivalIdx M) v) (M.f_nonneg_Iic (hv.2.trans hb_lt.le))
    have hint_on := (intervalIntegrable_iff_integrableOn_Icc_of_le hab_lt.le).mp
      (θstar.mul_f_intervalIntegrable (rivalIdx M) (hab_lt.trans hb_lt).le hb_lt.le)
    have hzero_ae : ∀ᵐ v ∂(volume.restrict (Icc (ab.1 : ℝ) (ab.2 : ℝ))),
        θstar.θ (rivalIdx M) v * M.f v = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_on).mp hint0
    rw [ae_restrict_iff' measurableSet_Icc] at hzero_ae
    filter_upwards [hzero_ae] with v hv hvmem
    exact (mul_eq_zero.mp (hv hvmem)).resolve_right
      (M.hf_pos v ⟨ha_gt.le.trans hvmem.1, hvmem.2.trans hb_lt.le⟩).ne'
  have hall_neg : ∀ᵐ v ∂volume, ∀ ab : ℚ × ℚ, GoodNeg ab →
      v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ 0 v = 0 :=
    ae_all_iff.mpr fun ab => by
      by_cases h : GoodNeg ab
      · filter_upwards [hae_neg_ab ab h] with v hv _ hvmem; exact hv hvmem
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have hall_pos : ∀ᵐ v ∂volume, ∀ ab : ℚ × ℚ, GoodPos ab →
      v ∈ Icc (ab.1 : ℝ) (ab.2 : ℝ) → θstar.θ (rivalIdx M) v = 0 :=
    ae_all_iff.mpr fun ab => by
      by_cases h : GoodPos ab
      · filter_upwards [hae_pos_ab ab h] with v hv _ hvmem; exact hv hvmem
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have hne_a : ∀ᵐ v : ℝ ∂volume, v ≠ M.a := ae_iff.mpr (by simp)
  have hne_1 : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := ae_iff.mpr (by simp)
  refine ⟨?_, hGstar_rival_lim⟩
  unfold IsSR
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hall_neg, hall_pos, hne_a, hne_1] with v hvneg hvpos hvna hvn1 hvIcc j k hjpos
  have hvIoo : v ∈ Ioo M.a 1 := ⟨lt_of_le_of_ne hvIcc.1 hvna.symm, lt_of_le_of_ne hvIcc.2 hvn1⟩
  rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl <;>
    rcases fin_eq_zero_or_rivalIdx M hm k with rfl | rfl
  · exact le_rfl
  · dsimp only [duopolyAPProfile]
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))]
    by_contra hlt; push Not at hlt
    have hσ_neg : apSigma M p₁ p₂ θstar v < 0 := by unfold apSigma; linarith
    have hcont : ContinuousWithinAt (apSigma M p₁ p₂ θstar) (Iic 1) v :=
      (apSigma_continuousOn M p₁ p₂ θstar).continuousWithinAt hvIcc.2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont ((-apSigma M p₁ p₂ θstar v) / 2) (by linarith)
    set r := min (δ / 2) (min (v - M.a) (1 - v))
    have hr_pos : 0 < r := lt_min (by linarith) (lt_min (sub_pos.mpr hvIoo.1) (sub_pos.mpr hvIoo.2))
    obtain ⟨qa, hqa1, hqa2⟩ := exists_rat_btwn (show v - r < v by linarith)
    obtain ⟨qb, hqb1, hqb2⟩ := exists_rat_btwn (show v < v + r by linarith)
    have hgood : GoodNeg (qa, qb) := by
      refine ⟨by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_left (v - M.a) (1 - v)],
              lt_trans hqa2 hqb1,
              by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)],
              fun u hu => ?_⟩
      have hd : dist u v < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr1 : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hu.1, hu.2]
      have hu1 : u ≤ 1 := by
        linarith [hu.2, min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)]
      have hb := hball hu1 hd
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
    have h0 := hvneg (qa, qb) hgood ⟨hqa2.le, hqb1.le⟩
    linarith
  · dsimp only [duopolyAPProfile]
    simp only [ite_true, ite_eq_right_iff.mpr (fun he => absurd he (rivalIdx_ne_zero M))]
    by_contra hlt; push Not at hlt
    have hσ_pos : 0 < apSigma M p₁ p₂ θstar v := by unfold apSigma; linarith
    have hcont : ContinuousWithinAt (apSigma M p₁ p₂ θstar) (Iic 1) v :=
      (apSigma_continuousOn M p₁ p₂ θstar).continuousWithinAt hvIcc.2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (apSigma M p₁ p₂ θstar v / 2) (by linarith)
    set r := min (δ / 2) (min (v - M.a) (1 - v))
    have hr_pos : 0 < r := lt_min (by linarith) (lt_min (sub_pos.mpr hvIoo.1) (sub_pos.mpr hvIoo.2))
    obtain ⟨qa, hqa1, hqa2⟩ := exists_rat_btwn (show v - r < v by linarith)
    obtain ⟨qb, hqb1, hqb2⟩ := exists_rat_btwn (show v < v + r by linarith)
    have hgood : GoodPos (qa, qb) := by
      refine ⟨by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_left (v - M.a) (1 - v)],
              lt_trans hqa2 hqb1,
              by linarith [min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)],
              fun u hu => ?_⟩
      have hd : dist u v < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr1 : r ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hu.1, hu.2]
      have hu1 : u ≤ 1 := by
        linarith [hu.2, min_le_right (δ / 2) (min (v - M.a) (1 - v)), min_le_right (v - M.a) (1 - v)]
      have hb := hball hu1 hd
      rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
    have h0 := hvpos (qa, qb) hgood ⟨hqa2.le, hqb1.le⟩
    linarith
  · exact le_rfl

/-- **Joint Continuity of Duopoly Continuation Buyer Surplus (`apBS_continuous`)** on `APParam × APParam`. -/
theorem apBS_continuous (M : Market) (hm : M.m = 2) :
    Continuous (fun q : APParam × APParam => apBS M hm q.1 q.2) := by
  rw [continuous_iff_seqContinuous]
  intro qs q₀ hq
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  rw [Filter.frequently_atTop] at hfreq
  have hnext : ∀ N : ℕ, ∃ k ≥ N, ε ≤ dist (apBS M hm (qs k).1 (qs k).2) (apBS M hm q₀.1 q₀.2) :=
    fun N => by obtain ⟨k, hk, hge⟩ := hfreq N; exact ⟨k, hk, hge⟩
  let φ : ℕ → ℕ := Nat.rec (hnext 0).choose (fun _ prev => (hnext (prev + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hnext (φ k + 1)).choose_spec.1
  have hφ_far : ∀ k, ε ≤ dist (apBS M hm (qs (φ k)).1 (qs (φ k)).2) (apBS M hm q₀.1 q₀.2) := by
    intro k
    cases k with
    | zero => exact (hnext 0).choose_spec.2
    | succ k => exact (hnext (φ k + 1)).choose_spec.2
  let θs : ℕ → VisitStrategy M := fun k => (exists_duopoly_ap_isSR M hm (qs (φ k)).1 (qs (φ k)).2).choose
  have hSRs : ∀ k, IsSR M (duopolyAPProfile M hm (qs (φ k)).1 (qs (φ k)).2) (θs k) :=
    fun k => (exists_duopoly_ap_isSR M hm (qs (φ k)).1 (qs (φ k)).2).choose_spec
  obtain ⟨G₀, hG₀, ψ, hψ_mono, hG_lim⟩ :=
    (isCompact_effDistSet M).isSeqCompact (fun k => effDistToC_mem M (θs k) 0)
  have hq_sub : Tendsto (fun k => qs (φ (ψ k))) atTop (𝓝 q₀) :=
    hq.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hp1 : Tendsto (fun k => (qs (φ (ψ k))).1) atTop (𝓝 q₀.1) :=
    (continuous_fst.tendsto q₀).comp hq_sub
  have hp2 : Tendsto (fun k => (qs (φ (ψ k))).2) atTop (𝓝 q₀.2) :=
    (continuous_snd.tendsto q₀).comp hq_sub
  obtain ⟨θstar, hθstar⟩ := exists_visitStrategy_of_effDist M hm hG₀
  obtain ⟨hSRstar, hGstar_rival_lim⟩ :=
    mln_isSR_of_effDist_limit M hm hp1 hp2 (fun k => hSRs (ψ k)) hG₀ hG_lim (fun v hv => hθstar v hv.2)
  have hGstar0 : effDistToC M θstar 0 = G₀ := by
    ext ⟨v, hv⟩; change effDist M θstar 0 v = G₀ ⟨v, hv⟩
    rw [hθstar v hv.2, extendUnitI_eq hv]
  -- Uniform convergence of both surpluses gives convergence of `apBS`!
  have hBS_lim : Tendsto (fun k => apBS M hm (qs (φ (ψ k))).1 (qs (φ (ψ k))).2) atTop
      (𝓝 (apBS M hm q₀.1 q₀.2)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨N1, hN1⟩ := mln_tendsto_surplus_apMech_unif M hp1
      (fun k => effDistToC_mem M (θs (ψ k)) 0) hG₀ hG_lim (η / (2 * (M.n : ℝ)))
      (div_pos hη (by have := M.n_pos_real; positivity))
    obtain ⟨N2, hN2⟩ := mln_tendsto_surplus_apMech_unif M hp2
      (fun k => effDistToC_mem M (θs (ψ k)) (rivalIdx M))
      (effDistToC_mem M θstar (rivalIdx M)) hGstar_rival_lim (η / (2 * (M.n : ℝ)))
      (div_pos hη (by have := M.n_pos_real; positivity))
    rw [Filter.eventually_atTop]
    refine ⟨max N1 N2, fun k hk => ?_⟩
    rw [Real.dist_eq,
        ← apBS_eq_aggBuyerSurplus M hm _ _ (hSRs (ψ k)),
        ← apBS_eq_aggBuyerSurplus M hm _ _ hSRstar,
        aggBuyerSurplus_eq_max_surplus M hm _ _ (hSRs (ψ k)),
        aggBuyerSurplus_eq_max_surplus M hm _ _ hSRstar]
    let g_k : ℝ → ℝ := fun v =>
      max (surplus M (apMech (qs (φ (ψ k))).1) (effDist M (θs (ψ k)) 0) v)
          (surplus M (apMech (qs (φ (ψ k))).2) (effDist M (θs (ψ k)) (rivalIdx M)) v)
    let g_0 : ℝ → ℝ := fun v =>
      max (surplus M (apMech q₀.1) (effDist M θstar 0) v)
          (surplus M (apMech q₀.2) (effDist M θstar (rivalIdx M)) v)
    have hcont_gk : ContinuousOn g_k (Icc M.a 1) :=
      ((surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ 0) (fun _ h => effDist_nonneg _ 0 h)
          (fun _ h => effDist_le_one _ 0 h)).mono (fun _ (hv : _ ∈ Icc M.a 1) => hv.2)).sup
        ((surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ (rivalIdx M))
          (fun _ h => effDist_nonneg _ (rivalIdx M) h)
          (fun _ h => effDist_le_one _ (rivalIdx M) h)).mono (fun _ (hv : _ ∈ Icc M.a 1) => hv.2))
    have hcont_g0 : ContinuousOn g_0 (Icc M.a 1) :=
      ((surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ 0) (fun _ h => effDist_nonneg _ 0 h)
          (fun _ h => effDist_le_one _ 0 h)).mono (fun _ (hv : _ ∈ Icc M.a 1) => hv.2)).sup
        ((surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ (rivalIdx M))
          (fun _ h => effDist_nonneg _ (rivalIdx M) h)
          (fun _ h => effDist_le_one _ (rivalIdx M) h)).mono (fun _ (hv : _ ∈ Icc M.a 1) => hv.2))
    have hi_k : IntervalIntegrable (fun v => g_k v * M.f v) volume M.a 1 :=
      ((hcont_gk.mul M.hf_cont).mono (by rw [uIcc_of_le M.ha1.le])).intervalIntegrable
    have hi_0 : IntervalIntegrable (fun v => g_0 v * M.f v) volume M.a 1 :=
      ((hcont_g0.mul M.hf_cont).mono (by rw [uIcc_of_le M.ha1.le])).intervalIntegrable
    have hdiff_eq : (M.n : ℝ) * (∫ v in M.a..1, g_k v * M.f v) -
        (M.n : ℝ) * (∫ v in M.a..1, g_0 v * M.f v) =
        (M.n : ℝ) * ∫ v in M.a..1, (g_k v - g_0 v) * M.f v := by
      rw [← mul_sub, ← intervalIntegral.integral_sub hi_k hi_0]
      congr 1; apply intervalIntegral.integral_congr; intro v _; ring
    rw [hdiff_eq, abs_mul, abs_of_pos M.n_pos_real]
    have hpt_bd : ∀ v ∈ Icc M.a 1, |g_k v - g_0 v| ≤ η / (2 * (M.n : ℝ)) := by
      intro v hv
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hv.1, hv.2⟩
      have h1 := hN1 k (le_trans (le_max_left _ _) hk) v hv01
      have h2 := hN2 k (le_trans (le_max_right _ _) hk) v hv01
      rw [← mln_surplus_effDistToC_eq M _ _ 0 hv01, ← hGstar0,
          ← mln_surplus_effDistToC_eq M _ _ 0 hv01] at h1
      rw [← mln_surplus_effDistToC_eq M _ _ (rivalIdx M) hv01,
          ← mln_surplus_effDistToC_eq M _ _ (rivalIdx M) hv01] at h2
      dsimp only [g_k, g_0]
      set a₁ := surplus M (apMech (qs (φ (ψ k))).1) (effDist M (θs (ψ k)) 0) v
      set a₂ := surplus M (apMech (qs (φ (ψ k))).2) (effDist M (θs (ψ k)) (rivalIdx M)) v
      set b₁ := surplus M (apMech q₀.1) (effDist M θstar 0) v
      set b₂ := surplus M (apMech q₀.2) (effDist M θstar (rivalIdx M)) v
      have ha1 := abs_lt.mp h1
      have ha2 := abs_lt.mp h2
      rw [abs_le]
      constructor
      · rcases le_total b₁ b₂ with hb | hb
        · rw [max_eq_right hb]; linarith [le_max_right a₁ a₂]
        · rw [max_eq_left hb]; linarith [le_max_left a₁ a₂]
      · rcases le_total a₁ a₂ with ha | ha
        · rw [max_eq_right ha]; linarith [le_max_right b₁ b₂]
        · rw [max_eq_left ha]; linarith [le_max_left b₁ b₂]
    have hint_bd : |∫ v in M.a..1, (g_k v - g_0 v) * M.f v| ≤ η / (2 * (M.n : ℝ)) := by
      have hi_abs : IntervalIntegrable (fun v => |g_k v - g_0 v| * M.f v) volume M.a 1 :=
        ((((hcont_gk.sub hcont_g0).abs).mul M.hf_cont).mono (by rw [uIcc_of_le M.ha1.le])).intervalIntegrable
      calc |∫ v in M.a..1, (g_k v - g_0 v) * M.f v|
          ≤ ∫ v in M.a..1, |(g_k v - g_0 v) * M.f v| :=
            intervalIntegral.abs_integral_le_integral_abs M.ha1.le
        _ = ∫ v in M.a..1, |g_k v - g_0 v| * M.f v := by
            apply intervalIntegral.integral_congr; intro v hv
            rw [uIcc_of_le M.ha1.le] at hv; dsimp only
            rw [abs_mul, abs_of_nonneg (M.f_nonneg_Iic hv.2)]
        _ ≤ ∫ v in M.a..1, (η / (2 * (M.n : ℝ))) * M.f v := by
            apply intervalIntegral.integral_mono_on M.ha1.le hi_abs
              ((M.f_intervalIntegrable M.ha1.le le_rfl).const_mul _)
            intro v hv
            exact mul_le_mul_of_nonneg_right (hpt_bd v hv) (M.f_nonneg_Iic hv.2)
        _ = η / (2 * (M.n : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, M.integral_f M.ha1.le le_rfl, M.hF_1, M.hF_a]
            ring
    have hmul := mul_le_mul_of_nonneg_left hint_bd M.n_pos_real.le
    have hsimp : (M.n : ℝ) * (η / (2 * (M.n : ℝ))) = η / 2 := by field_simp [M.n_pos_real.ne']
    linarith
  have hclose := Metric.tendsto_nhds.mp hBS_lim ε hε
  obtain ⟨k, hk⟩ := hclose.exists
  linarith [hφ_far (ψ k)]

/-- **Joint Continuity of Duopoly Continuation Total Welfare (`apWelfare_continuous`)** on `APParam × APParam`. -/
theorem apWelfare_continuous (M : Market) (hm : M.m = 2) :
    Continuous (fun q : APParam × APParam => apWelfare M hm q.1 q.2) := by
  have heq : (fun q : APParam × APParam => apWelfare M hm q.1 q.2) =
      (fun q => apRev M hm q.1 q.2 + apRev M hm q.2 q.1 + apBS M hm q.1 q.2) := by
    ext q; exact (apRev_add_apRev_add_apBS M hm q.1 q.2).symm
  rw [heq]
  have h1 := apRev_continuous M hm
  have h2 := (apRev_continuous M hm).comp continuous_swap
  have h3 := apBS_continuous M hm
  exact (h1.add h2).add h3

/-! #### Expected Mixed Outcomes & Accounting -/

/-- Expected per-seller revenue under a symmetric mixed asking-price strategy `σ`. -/
noncomputable def mixedAPRev (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) : ℝ :=
  ∫ p₁, ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)

/-- Expected aggregate buyer surplus under a symmetric mixed asking-price strategy `σ`. -/
noncomputable def mixedAPBS (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) : ℝ :=
  ∫ p₁, ∫ p₂, apBS M hm p₁ p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)

/-- Expected total welfare under a symmetric mixed asking-price strategy `σ`. -/
noncomputable def mixedAPWelfare (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) : ℝ :=
  ∫ p₁, ∫ p₂, apWelfare M hm p₁ p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)

/-- Any continuous real-valued function on a compact metric space is integrable against any
finite Borel measure. -/
private lemma continuous_integrable_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x (mem_univ x))

/-- Currying continuity in the second coordinate (avoids unfolding `apRev` / `apBS`). -/
private lemma continuous_curry_right {F : APParam × APParam → ℝ} (hF : Continuous F) (p₁ : APParam) :
    Continuous (fun p₂ : APParam => F (p₁, p₂)) :=
  hF.comp (continuous_const.prodMk continuous_id)

/-- Continuous inner integral `p₁ ↦ ∫ p₂, F(p₁, p₂) ∂σ` on compact `APParam` (via uniform continuity). -/
private lemma continuous_integral_apParam (σ : ProbabilityMeasure APParam)
    {F : APParam × APParam → ℝ} (hF : Continuous F) :
    Continuous (fun p₁ : APParam => ∫ p₂, F (p₁, p₂) ∂(σ : Measure APParam)) := by
  rw [Metric.continuous_iff]
  intro p₁ ε hε
  have huc := isCompact_univ.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun p₁' hp₁' => ?_⟩
  have hi1 : Integrable (fun p₂ => F (p₁', p₂)) (σ : Measure APParam) :=
    continuous_integrable_of_compact (hF.comp (continuous_const.prodMk continuous_id))
  have hi2 : Integrable (fun p₂ => F (p₁, p₂)) (σ : Measure APParam) :=
    continuous_integrable_of_compact (hF.comp (continuous_const.prodMk continuous_id))
  rw [Real.dist_eq, ← integral_sub hi1 hi2]
  have hbd : ∀ p₂ : APParam, ‖F (p₁', p₂) - F (p₁, p₂)‖ ≤ ε / 2 := by
    intro p₂
    have hdist : dist (p₁', p₂) (p₁, p₂) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hp₁'
    have h := hδ_spec (p₁', p₂) (mem_univ _) (p₁, p₂) (mem_univ _) hdist
    rw [Real.dist_eq] at h; rw [Real.norm_eq_abs]; exact h.le
  have hnorm := norm_integral_le_of_norm_le_const (μ := (σ : Measure APParam))
    (C := ε / 2) (Filter.Eventually.of_forall hbd)
  rw [Real.norm_eq_abs] at hnorm
  have hreal : (σ : Measure APParam).real Set.univ = 1 := by
    rw [Measure.real, measure_univ]; simp
  rw [hreal, mul_one] at hnorm
  linarith

/-- Mixed accounting identity `2 * mixedAPRev + mixedAPBS = mixedAPWelfare`. -/
theorem mixedAP_accounting (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) :
    2 * mixedAPRev M hm σ + mixedAPBS M hm σ = mixedAPWelfare M hm σ := by
  have hR_cont := apRev_continuous M hm
  have hRsw_cont : Continuous (fun q : APParam × APParam => apRev M hm q.2 q.1) := by
    change Continuous ((fun q : APParam × APParam => apRev M hm q.1 q.2) ∘ Prod.swap)
    exact hR_cont.comp continuous_swap
  have hBS_cont := apBS_continuous M hm
  have hR_prod : Integrable (fun q : APParam × APParam => apRev M hm q.2 q.1)
      ((σ : Measure APParam).prod (σ : Measure APParam)) :=
    continuous_integrable_of_compact hRsw_cont
  have hswap : (∫ p₁, ∫ p₂, apRev M hm p₂ p₁ ∂(σ : Measure APParam) ∂(σ : Measure APParam)) =
      mixedAPRev M hm σ := by
    unfold mixedAPRev
    exact MeasureTheory.integral_integral_swap hR_prod
  have hinner : ∀ p₁ : APParam,
      (∫ p₂, apWelfare M hm p₁ p₂ ∂(σ : Measure APParam)) =
      (∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam)) +
      (∫ p₂, apRev M hm p₂ p₁ ∂(σ : Measure APParam)) +
      (∫ p₂, apBS M hm p₁ p₂ ∂(σ : Measure APParam)) := by
    intro p₁
    have h1 : Integrable (fun p₂ => apRev M hm p₁ p₂) (σ : Measure APParam) :=
      continuous_integrable_of_compact (continuous_curry_right hR_cont p₁)
    have h2 : Integrable (fun p₂ => apRev M hm p₂ p₁) (σ : Measure APParam) :=
      continuous_integrable_of_compact (continuous_curry_right hRsw_cont p₁)
    have h3 : Integrable (fun p₂ => apBS M hm p₁ p₂) (σ : Measure APParam) :=
      continuous_integrable_of_compact (continuous_curry_right hBS_cont p₁)
    have h12 : Integrable (fun p₂ => apRev M hm p₁ p₂ + apRev M hm p₂ p₁) (σ : Measure APParam) :=
      h1.add h2
    have heq : (fun p₂ => apWelfare M hm p₁ p₂) =
        (fun p₂ => (apRev M hm p₁ p₂ + apRev M hm p₂ p₁) + apBS M hm p₁ p₂) := by
      ext p₂; exact (apRev_add_apRev_add_apBS M hm p₁ p₂).symm
    rw [heq, integral_add h12 h3, integral_add h1 h2]
  unfold mixedAPWelfare
  simp_rw [hinner]
  have ho1 : Integrable (fun p₁ => ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam)) (σ : Measure APParam) :=
    continuous_integrable_of_compact (continuous_integral_apParam σ hR_cont)
  have ho2 : Integrable (fun p₁ => ∫ p₂, apRev M hm p₂ p₁ ∂(σ : Measure APParam)) (σ : Measure APParam) :=
    continuous_integrable_of_compact (continuous_integral_apParam σ hRsw_cont)
  have ho3 : Integrable (fun p₁ => ∫ p₂, apBS M hm p₁ p₂ ∂(σ : Measure APParam)) (σ : Measure APParam) :=
    continuous_integrable_of_compact (continuous_integral_apParam σ hBS_cont)
  have ho12 : Integrable (fun p₁ => (∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam)) +
      (∫ p₂, apRev M hm p₂ p₁ ∂(σ : Measure APParam))) (σ : Measure APParam) := ho1.add ho2
  have hsum_out :
      (∫ p₁, (((∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam)) +
        (∫ p₂, apRev M hm p₂ p₁ ∂(σ : Measure APParam))) +
        (∫ p₂, apBS M hm p₁ p₂ ∂(σ : Measure APParam))) ∂(σ : Measure APParam)) =
      (∫ p₁, ∫ p₂, apRev M hm p₁ p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)) +
      (∫ p₁, ∫ p₂, apRev M hm p₂ p₁ ∂(σ : Measure APParam) ∂(σ : Measure APParam)) +
      (∫ p₁, ∫ p₂, apBS M hm p₁ p₂ ∂(σ : Measure APParam) ∂(σ : Measure APParam)) := by
    rw [integral_add ho12 ho3, integral_add ho1 ho2]
  rw [hsum_out, hswap]
  unfold mixedAPRev mixedAPBS
  ring

lemma mixedAPBS_nonneg (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) :
    0 ≤ mixedAPBS M hm σ := by
  unfold mixedAPBS
  exact integral_nonneg fun p₁ => integral_nonneg fun p₂ => apBS_nonneg M hm p₁ p₂

lemma mixedAPWelfare_le_two (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) :
    mixedAPWelfare M hm σ ≤ 2 := by
  unfold mixedAPWelfare
  have hW_cont := apWelfare_continuous M hm
  have hinner : ∀ p₁ : APParam, ∫ p₂, apWelfare M hm p₁ p₂ ∂(σ : Measure APParam) ≤ 2 := by
    intro p₁
    have hle := integral_mono (continuous_integrable_of_compact (μ := (σ : Measure APParam))
      (hW_cont.comp (continuous_const.prodMk continuous_id)))
      (integrable_const (2 : ℝ)) (fun p₂ => apWelfare_le_two M hm p₁ p₂)
    simpa [Measure.real, measure_univ] using hle
  have houter := integral_mono (continuous_integrable_of_compact (μ := (σ : Measure APParam))
    (continuous_integral_apParam σ hW_cont)) (integrable_const (2 : ℝ)) hinner
  simpa [Measure.real, measure_univ] using houter

lemma mixedAPRev_le_one (M : Market) (hm : M.m = 2) (σ : ProbabilityMeasure APParam) :
    mixedAPRev M hm σ ≤ 1 := by
  linarith [mixedAP_accounting M hm σ, mixedAPBS_nonneg M hm σ, mixedAPWelfare_le_two M hm σ]

end MixedOutcomes

/-! ### Section 2: Part A — Large-`n` Payoff, Buyer-Surplus, and Efficiency Convergence -/

section LargeNConvergence

/-- Elementary log bound: for every `x > 0`, `Real.log x ≤ 4 * √(√x)`. -/
private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have h1 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hlog : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos h1
  rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx.le] at hlog
  linarith

/-- Elementary log lower bound on `[0, 1/2]`: `Real.log (1 - x) ≥ -x - 2 * x ^ 2`. -/
private lemma log_one_sub_ge {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hinv : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  have halg : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
    have hrew : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
    rw [hrew, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Revenue lower bound for `SPA(r)` from eligible traffic `t₁ = 1 - G₁(r)`:
`sellerRev M (SPA r) θ 0 ≥ r * (1 - (1 - t₁)^M.n)`. -/
private lemma sellerRev_spa_ge_of_traffic (M : Market) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (θ : VisitStrategy M) :
    r * (1 - (effDist M θ 0 r) ^ M.n) ≤
      sellerRev M (apMech (APParam.spa r hr0 hr1)) θ 0 := by
  let p₁ := APParam.spa r hr0 hr1
  let G₁ := effDist M θ 0
  have hG1_mono := vs_effDist_monotoneOn θ 0
  have hG1_nn : ∀ v ≤ 1, 0 ≤ G₁ v := fun v hv => effDist_nonneg θ 0 hv
  have hG1_le1 : ∀ v ≤ 1, G₁ v ≤ 1 := fun v hv => effDist_le_one θ 0 hv
  have hpay_ge : ∀ v ∈ Icc (0 : ℝ) 1,
      r * alloc M (apMech p₁) G₁ v ≤ payment M (apMech p₁) G₁ v := by
    intro v hv
    rcases lt_or_ge v r with hlt | hge
    · have hxr : alloc M (apMech p₁) G₁ v = 0 := alloc_apMech_lt_r M p₁ G₁ hlt
      have hsr : surplus M (apMech p₁) G₁ v = 0 :=
        surplus_zero_of_le_r M (apMech p₁) G₁ hv.1 (by rw [apMech_r]; exact hlt.le)
      unfold payment; rw [hxr, hsr]; ring_nf; exact le_rfl
    · have hsr0 : surplus M (apMech p₁) G₁ r = 0 :=
        surplus_zero_of_le_r M (apMech p₁) G₁ hr0 (by rw [apMech_r]; rfl)
      have hsub := surplus_sub M (apMech p₁) G₁ hG1_mono hG1_nn hr1 hv.2
      rw [hsr0, sub_zero] at hsub
      have hs_le : surplus M (apMech p₁) G₁ v ≤ (v - r) * alloc M (apMech p₁) G₁ v := by
        rw [hsub]
        have hc : ∫ _ in r..v, alloc M (apMech p₁) G₁ v = (v - r) * alloc M (apMech p₁) G₁ v := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc]
        exact intervalIntegral.integral_mono_on hge
          (alloc_intervalIntegrable M (apMech p₁) G₁ hG1_mono hG1_nn hr1 hv.2)
          intervalIntegrable_const
          (fun u hu => vs_alloc_monotoneOn M (apMech p₁) G₁ hG1_mono hG1_nn
            (hu.2.trans hv.2) hv.2 hu.2)
      unfold payment; linarith
  have hi_x : IntervalIntegrable (fun v => r * (alloc M (apMech p₁) G₁ v * θ.θ 0 v * M.f v))
      volume M.a 1 := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
    have hw_on : IntegrableOn (fun v => θ.θ 0 v * M.f v) (Ioc M.a 1) volume :=
      (θ.mul_f_intervalIntegrable 0 M.ha1.le le_rfl).1
    have hxm : AEStronglyMeasurable (alloc M (apMech p₁) G₁) (volume.restrict (Ioc M.a 1)) :=
      (alloc_intervalIntegrable M (apMech p₁) G₁ hG1_mono hG1_nn M.ha1.le le_rfl).1.aestronglyMeasurable
    have heq : (fun v => alloc M (apMech p₁) G₁ v * θ.θ 0 v * M.f v) =
        (fun v => alloc M (apMech p₁) G₁ v * (θ.θ 0 v * M.f v)) := by ext v; ring
    rw [heq]
    refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hw0 : 0 ≤ θ.θ 0 v * M.f v := mul_nonneg (θ.hnonneg 0 v) (M.f_nonneg_Iic hv.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alloc_nonneg M (apMech p₁) G₁ hG1_nn hv.2),
      abs_of_nonneg hw0]
    exact mul_le_of_le_one_left hw0 (alloc_le_one M (apMech p₁) G₁ hG1_nn hG1_le1 hv.2)
  unfold sellerRev
  have hle := intervalIntegral.integral_mono_on M.ha1.le hi_x (apMech_integrables M p₁ θ 0).2.2
    fun v hv => by
      have hp := hpay_ge v ⟨M.ha0.trans hv.1, hv.2⟩
      have hwf : 0 ≤ θ.θ 0 v * M.f v := mul_nonneg (θ.hnonneg 0 v) (M.f_nonneg_Iic hv.2)
      have hmul := mul_le_mul_of_nonneg_right hp hwf
      linarith only [hmul, show r * (alloc M (apMech p₁) G₁ v * θ.θ 0 v * M.f v) =
        (r * alloc M (apMech p₁) G₁ v) * (θ.θ 0 v * M.f v) by ring,
        show payment M (apMech p₁) G₁ v * θ.θ 0 v * M.f v =
        payment M (apMech p₁) G₁ v * (θ.θ 0 v * M.f v) by ring]
  rw [intervalIntegral.integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle M.n_pos_real.le
  have halloc := apMech_alloc_integral M p₁ θ 0
  have hp1r : p₁.r = r := APParam.spa_r r hr0 hr1
  rw [hp1r] at halloc
  have hrew : (M.n : ℝ) * (r * ∫ v in M.a..1, alloc M (apMech p₁) G₁ v * θ.θ 0 v * M.f v) =
      r * ((M.n : ℝ) * ∫ v in M.a..1, alloc M (apMech p₁) G₁ v * θ.θ 0 v * M.f v) := by ring
  rw [hrew, halloc] at hmul
  exact hmul

/-- Border upper bound on rival top surplus `s₂(1)` in terms of `1 / n` and seller 0's traffic
`t₁ = 1 - effDist Mn θ 0 (1 - ε)`. -/
private lemma border_surplus_rival_le (M : Market) (hm : M.m = 2) {ε fmin : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 - M.a) (h1ε0 : 0 ≤ 1 - ε) (h1ε1 : 1 - ε ≤ 1)
    (hfmin : 0 < fmin) (hf_lo : ∀ v ∈ Icc M.a 1, fmin ≤ M.f v)
    (p₂ : APParam) (θ : VisitStrategy M) :
    surplus M (apMech p₂) (effDist M θ (rivalIdx M)) 1 ≤
      (1 / (ε * fmin)) * (1 / (M.n : ℝ) + (1 - effDist M θ 0 (1 - ε))) := by
  have h1ε_gt_a : M.a < 1 - ε := by linarith
  have hn_pos : (0 : ℝ) < (M.n : ℝ) := M.n_pos_real
  set t₁ := 1 - effDist M θ 0 (1 - ε)
  let G₂ := effDist M θ (rivalIdx M)
  let x₂ : ℝ → ℝ := alloc M (apMech p₂) G₂
  have hG2_mono : MonotoneOn G₂ (Iic 1) := vs_effDist_monotoneOn θ (rivalIdx M)
  have hG2_nn : ∀ v ≤ 1, 0 ≤ G₂ v := fun v hv => effDist_nonneg θ (rivalIdx M) hv
  have hG2_le1 : ∀ v ≤ 1, G₂ v ≤ 1 := fun v hv => effDist_le_one θ (rivalIdx M) hv
  have hx2_mono : MonotoneOn x₂ (Iic 1) := vs_alloc_monotoneOn M (apMech p₂) G₂ hG2_mono hG2_nn
  have hx2_int_lo : IntervalIntegrable x₂ volume 0 (1 - ε) :=
    alloc_intervalIntegrable M (apMech p₂) G₂ hG2_mono hG2_nn zero_le_one h1ε1
  have hx2_int_hi : IntervalIntegrable x₂ volume (1 - ε) 1 :=
    alloc_intervalIntegrable M (apMech p₂) G₂ hG2_mono hG2_nn h1ε1 le_rfl
  have hx2_w2_int : ∀ c d : ℝ, M.a ≤ c → c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun u => x₂ u * θ.θ (rivalIdx M) u * M.f u) volume c d := by
    intro c d hca hcd hd1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have hw_on : IntegrableOn (fun u => θ.θ (rivalIdx M) u * M.f u) (Ioc c d) volume :=
      (θ.mul_f_intervalIntegrable (rivalIdx M) (hcd.trans hd1) hd1).1
    have hxm : AEStronglyMeasurable x₂ (volume.restrict (Ioc c d)) :=
      (alloc_intervalIntegrable M (apMech p₂) G₂ hG2_mono hG2_nn (hcd.trans hd1) hd1).1.aestronglyMeasurable
    have heq : (fun u => x₂ u * θ.θ (rivalIdx M) u * M.f u) =
        (fun u => x₂ u * (θ.θ (rivalIdx M) u * M.f u)) := by ext u; ring
    rw [heq]
    refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : u ≤ 1 := hu.2.trans hd1
    have hw0 : 0 ≤ θ.θ (rivalIdx M) u * M.f u := mul_nonneg (θ.hnonneg _ u) (M.f_nonneg_Iic hu1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (alloc_nonneg M (apMech p₂) G₂ hG2_nn hu1),
      abs_of_nonneg hw0]
    exact mul_le_of_le_one_left hw0 (alloc_le_one M (apMech p₂) G₂ hG2_nn hG2_le1 hu1)
  have hborder : fmin * ∫ u in (1 - ε)..1, x₂ u ≤ 1 / (M.n : ℝ) + t₁ := by
    rw [← intervalIntegral.integral_const_mul]
    have h1 : ∫ u in (1 - ε)..1, fmin * x₂ u ≤
        ∫ u in (1 - ε)..1, (x₂ u * θ.θ (rivalIdx M) u * M.f u + θ.θ 0 u * M.f u) := by
      apply intervalIntegral.integral_mono_on h1ε1 (hx2_int_hi.const_mul fmin)
        ((hx2_w2_int (1 - ε) 1 h1ε_gt_a.le h1ε1 le_rfl).add (θ.mul_f_intervalIntegrable 0 h1ε1 le_rfl))
      intro u hu
      have hu_cc : u ∈ Icc M.a 1 := ⟨h1ε_gt_a.le.trans hu.1, hu.2⟩
      have hfu : fmin ≤ M.f u := hf_lo u hu_cc
      have hx0 := alloc_nonneg M (apMech p₂) G₂ hG2_nn hu.2
      have hx1 := alloc_le_one M (apMech p₂) G₂ hG2_nn hG2_le1 hu.2
      have hsum := duopoly_theta_sum M hm θ hu_cc
      have h0nn : 0 ≤ θ.θ 0 u * M.f u := mul_nonneg (θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2)
      have hstep1 : fmin * x₂ u ≤ x₂ u * M.f u := by nlinarith
      have hstep2 : x₂ u * M.f u = x₂ u * θ.θ (rivalIdx M) u * M.f u + x₂ u * (θ.θ 0 u * M.f u) := by
        have : x₂ u * M.f u = x₂ u * (θ.θ 0 u + θ.θ (rivalIdx M) u) * M.f u := by rw [hsum, mul_one]
        rw [this]; ring
      have hstep3 : x₂ u * (θ.θ 0 u * M.f u) ≤ θ.θ 0 u * M.f u := mul_le_of_le_one_left h0nn hx1
      linarith only [hstep1, hstep2, hstep3]
    rw [intervalIntegral.integral_add (hx2_w2_int (1 - ε) 1 h1ε_gt_a.le h1ε1 le_rfl)
        (θ.mul_f_intervalIntegrable 0 h1ε1 le_rfl)] at h1
    have htail2 : ∫ u in (1 - ε)..1, x₂ u * θ.θ (rivalIdx M) u * M.f u ≤ 1 / (M.n : ℝ) := by
      have hnn_lo : 0 ≤ ∫ u in M.a..(1 - ε), x₂ u * θ.θ (rivalIdx M) u * M.f u :=
        intervalIntegral.integral_nonneg h1ε_gt_a.le fun u hu =>
          mul_nonneg (mul_nonneg (alloc_nonneg M (apMech p₂) G₂ hG2_nn (hu.2.trans h1ε1))
            (θ.hnonneg _ u)) (M.f_nonneg_Iic (hu.2.trans h1ε1))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hx2_w2_int M.a (1 - ε) le_rfl h1ε_gt_a.le h1ε1)
        (hx2_w2_int (1 - ε) 1 h1ε_gt_a.le h1ε1 le_rfl)
      have halloc := apMech_alloc_integral M p₂ θ (rivalIdx M)
      have hfull_le : (M.n : ℝ) * ∫ u in M.a..1, x₂ u * θ.θ (rivalIdx M) u * M.f u ≤ 1 := by
        change (M.n : ℝ) * ∫ u in M.a..1, alloc M (apMech p₂) G₂ u * θ.θ (rivalIdx M) u * M.f u ≤ 1
        rw [halloc]; linarith [pow_nonneg (hG2_nn p₂.r p₂.hr1) M.n]
      have htail_le : ∫ u in (1 - ε)..1, x₂ u * θ.θ (rivalIdx M) u * M.f u ≤
          ∫ u in M.a..1, x₂ u * θ.θ (rivalIdx M) u * M.f u := by linarith only [hnn_lo, hadd]
      have hmul_le := mul_le_mul_of_nonneg_left htail_le hn_pos.le
      rw [le_div_iff₀' hn_pos]; linarith only [hmul_le, hfull_le]
    have ht1_eq : ∫ u in (1 - ε)..1, θ.θ 0 u * M.f u = t₁ := by
      dsimp [t₁, effDist]; ring
    linarith only [h1, htail2, ht1_eq]
  unfold surplus
  rw [← intervalIntegral.integral_add_adjacent_intervals hx2_int_lo hx2_int_hi]
  have hlo : ∫ u in (0 : ℝ)..(1 - ε), x₂ u ≤ (1 - ε) * x₂ (1 - ε) := by
    have hc : ∫ _ in (0 : ℝ)..(1 - ε), x₂ (1 - ε) = (1 - ε) * x₂ (1 - ε) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hc]
    exact intervalIntegral.integral_mono_on h1ε0 hx2_int_lo intervalIntegrable_const
      (fun u hu => hx2_mono (hu.2.trans h1ε1) h1ε1 hu.2)
  have hhi : ε * x₂ (1 - ε) ≤ ∫ u in (1 - ε)..1, x₂ u := by
    have hc : ∫ _ in (1 - ε)..1, x₂ (1 - ε) = ε * x₂ (1 - ε) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hc]
    exact intervalIntegral.integral_mono_on h1ε1 intervalIntegrable_const hx2_int_hi
      (fun u hu => hx2_mono h1ε1 hu.2 hu.1)
  have h1 : (∫ u in (0 : ℝ)..(1 - ε), x₂ u) + (∫ u in (1 - ε)..1, x₂ u) ≤
      (1 / ε) * ∫ u in (1 - ε)..1, x₂ u := by
    have hmul : ε * ((∫ u in (0 : ℝ)..(1 - ε), x₂ u) + (∫ u in (1 - ε)..1, x₂ u)) ≤
        ∫ u in (1 - ε)..1, x₂ u := by nlinarith
    rw [one_div_mul_eq_div, le_div_iff₀ hε0]; linarith
  have h2 : ∫ u in (1 - ε)..1, x₂ u ≤ (1 / fmin) * (1 / (M.n : ℝ) + t₁) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hfmin]; linarith
  calc (∫ u in (0 : ℝ)..(1 - ε), x₂ u) + (∫ u in (1 - ε)..1, x₂ u)
      ≤ (1 / ε) * ∫ u in (1 - ε)..1, x₂ u := h1
    _ ≤ (1 / ε) * ((1 / fmin) * (1 / (M.n : ℝ) + t₁)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / (ε * fmin)) * (1 / (M.n : ℝ) + t₁) := by ring

/-- **Uniform Border Traffic and Revenue Lower Bound for `SPA(1 - ε)`**:
For any `ε ∈ (0, 1 - M.a)`, there exists `N ≥ 2` such that for every `n ≥ N` and every
`p₂ : APParam`, in every `IsSR` continuation `θ` of `(SPA(1 - ε), apMech p₂)` at `M.br_atN n`,
seller `0`'s eligible traffic satisfies `t₁ ≥ log n / (2 n)`, and consequently
`apRev (M.br_atN n) hm (APParam.spa (1 - ε) ...) p₂ ≥ (1 - ε) * (1 - 1 / √n)`. -/
theorem apRev_spa_high_lower_bound (M : Market) (hm : M.m = 2) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 - M.a)
    (h1ε0 : 0 ≤ 1 - ε := by linarith [M.ha0]) (h1ε1 : 1 - ε ≤ 1 := by linarith) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ p₂ : APParam,
      (∀ θ : VisitStrategy (M.br_atN n),
        IsSR (M.br_atN n) (duopolyAPProfile (M.br_atN n) hm (APParam.spa (1 - ε) h1ε0 h1ε1) p₂) θ →
        Real.log (n : ℝ) / (2 * (n : ℝ)) ≤ 1 - effDist (M.br_atN n) θ 0 (1 - ε)) ∧
      (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) ≤
        apRev (M.br_atN n) hm (APParam.spa (1 - ε) h1ε0 h1ε1) p₂ := by
  obtain ⟨fmin, hfmin, hf_lo⟩ := M.exists_f_min
  have h1ε_gt_a : M.a < 1 - ε := by linarith
  -- Choose `N` large enough for all four elementary `n`-asymptotics (independent of `p₂`!)
  have hlim1 : Tendsto (fun n : ℕ => (8 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim2 : Tendsto (fun n : ℕ =>
      (1 / (ε * fmin)) * (1 / Real.sqrt (n : ℝ) + 2 / Real.sqrt (Real.sqrt (n : ℝ)))) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hb : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa using (ha.add hb).const_mul (1 / (ε * fmin))
  have hlim3 : Tendsto (fun n : ℕ => ε / (4 * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  have hlim4 : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hev : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧
      (8 : ℝ) / Real.sqrt (n : ℝ) ≤ Real.log 2 ∧
      (1 / (ε * fmin)) * (1 / Real.sqrt (n : ℝ) + 2 / Real.sqrt (Real.sqrt (n : ℝ))) ≤ ε / 4 ∧
      ε / (4 * Real.sqrt (n : ℝ)) < ε ∧
      (2 : ℝ) / Real.sqrt (Real.sqrt (n : ℝ)) < fmin * ε / 4 := by
    filter_upwards [eventually_ge_atTop 4,
      hlim1.eventually (Iic_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2))),
      hlim2.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
      hlim3.eventually (Iio_mem_nhds hε0),
      hlim4.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < fmin * ε / 4))] with n h4 h1 h2 h3 h4'
    exact ⟨h4, h1, h2, h3, h4'⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 2, le_max_right _ _, fun n hn p₂ => ?_⟩
  obtain ⟨hn4, hcond1, hcond2, hcond3, hcond4⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hn2 : 2 ≤ n := by omega
  set Mn := M.br_atN n
  have hMn_n : Mn.n = n := M.br_atN_n hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hssqrt_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsqrt_pos
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_bd : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (n : ℝ)) :=
    log_le_four_sqrt_sqrt hn_pos
  have hlog_half : Real.log (n : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
    have hle : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    rw [div_le_iff₀ (by positivity)]; linarith
  -- Part 1: Traffic lower bound for every `IsSR` continuation `θ`
  have htraffic : ∀ θ : VisitStrategy Mn,
      IsSR Mn (duopolyAPProfile Mn hm (APParam.spa (1 - ε) h1ε0 h1ε1) p₂) θ →
      Real.log (n : ℝ) / (2 * (n : ℝ)) ≤ 1 - effDist Mn θ 0 (1 - ε) := by
    intro θ hSR
    by_contra hlt; push Not at hlt
    set t₁ := 1 - effDist Mn θ 0 (1 - ε)
    have ht1_nn : 0 ≤ t₁ := by dsimp [t₁]; linarith [effDist_le_one θ 0 h1ε1]
    have ht1_half : t₁ ≤ 1 / 2 := hlt.le.trans hlog_half
    -- Step 1-2: Upper bound on `s₂(1)` via Border bound
    let G₁ := effDist Mn θ 0
    let G₂ := effDist Mn θ (rivalIdx Mn)
    have hG2_mono : MonotoneOn G₂ (Iic 1) := vs_effDist_monotoneOn θ (rivalIdx Mn)
    have hG2_nn : ∀ v ≤ 1, 0 ≤ G₂ v := fun v hv => effDist_nonneg θ (rivalIdx Mn) hv
    have hs2_le : surplus Mn (apMech p₂) G₂ 1 ≤ (1 / (ε * fmin)) * (1 / (n : ℝ) + t₁) := by
      have h := border_surplus_rival_le Mn hm hε0 hε1 h1ε0 h1ε1 hfmin hf_lo p₂ θ
      rwa [hMn_n] at h
    -- Step 3: Lower bound on `s₁(1)`
    have hs1_ge : ε * (1 - t₁) ^ (n - 1) ≤ surplus Mn (apMech (APParam.spa (1 - ε) h1ε0 h1ε1)) G₁ 1 := by
      have hsp := surplus_apMech_ge_β Mn (APParam.spa (1 - ε) h1ε0 h1ε1) G₁
        (vs_effDist_monotoneOn θ 0) (fun _ h => effDist_nonneg θ 0 h) h1ε1 le_rfl
      rw [APParam.spa_r, APParam.spa_β, sub_self, zero_mul, zero_add, hMn_n] at hsp
      rw [hsp]
      have hc : ∫ _ in (1 - ε)..1, (1 - t₁) ^ (n - 1) = ε * (1 - t₁) ^ (n - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      apply intervalIntegral.integral_mono_on h1ε1 intervalIntegrable_const
        (((effDist_continuousOn θ 0).mono (by rw [uIcc_of_le h1ε1]; exact fun _ hv => hv.2)).pow _).intervalIntegrable
      intro u hu
      have hge : 1 - t₁ ≤ G₁ u := by
        have hmono := vs_effDist_monotoneOn θ 0 h1ε1 hu.2 hu.1
        dsimp [t₁, G₁]; linarith
      exact pow_le_pow_left₀ (by linarith) hge _
    -- Step 4: Lower bound `(1 - t₁)^(n - 1) ≥ 1 / (2 * √n)`
    have hpow_ge : 1 / (2 * Real.sqrt (n : ℝ)) ≤ (1 - t₁) ^ (n - 1) := by
      have h1t_pos : 0 < 1 - t₁ := by linarith
      have hlog_ge := log_one_sub_ge ht1_nn ht1_half
      have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) := by
        have hsq := mul_self_le_mul_self hlog_nn hlog_bd
        have hr : (4 * Real.sqrt (Real.sqrt (n : ℝ))) * (4 * Real.sqrt (Real.sqrt (n : ℝ))) =
            16 * Real.sqrt (n : ℝ) := by
          calc _ = 16 * (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ))) := by ring
            _ = 16 * Real.sqrt (n : ℝ) := by rw [Real.mul_self_sqrt hsqrt_pos.le]
        linarith
      have h2t2 : 2 * (n : ℝ) * t₁ ^ 2 ≤ Real.log 2 := by
        have ht2 : t₁ ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (4 * (n : ℝ) ^ 2) := by
          have hsq := mul_self_le_mul_self ht1_nn hlt.le
          have hrew : (Real.log (n : ℝ) / (2 * (n : ℝ))) * (Real.log (n : ℝ) / (2 * (n : ℝ))) =
              (Real.log (n : ℝ)) ^ 2 / (4 * (n : ℝ) ^ 2) := by ring
          linarith
        have h1 : 2 * (n : ℝ) * t₁ ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 / (2 * (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
          have hsimp : 2 * (n : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (4 * (n : ℝ) ^ 2)) =
              (Real.log (n : ℝ)) ^ 2 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
          linarith
        have h2 : (Real.log (n : ℝ)) ^ 2 / (2 * (n : ℝ)) ≤ 8 / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
          have hns : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          nlinarith
        linarith
      have hexp_arg : -(Real.log (n : ℝ) / 2) - Real.log 2 ≤ ((n - 1 : ℕ) : ℝ) * Real.log (1 - t₁) := by
        have hlog_neg : Real.log (1 - t₁) ≤ 0 := Real.log_nonpos h1t_pos.le (by linarith)
        have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have h1 : (n : ℝ) * Real.log (1 - t₁) ≤ ((n - 1 : ℕ) : ℝ) * Real.log (1 - t₁) := by nlinarith
        have h2 : -(n : ℝ) * t₁ - 2 * (n : ℝ) * t₁ ^ 2 ≤ (n : ℝ) * Real.log (1 - t₁) := by nlinarith
        have h3 : (n : ℝ) * t₁ ≤ Real.log (n : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_left hlt.le hn_pos.le
          have hsimp : (n : ℝ) * (Real.log (n : ℝ) / (2 * (n : ℝ))) = Real.log (n : ℝ) / 2 := by
            field_simp [hn_pos.ne']
          linarith
        linarith
      have hexp := Real.exp_le_exp.mpr hexp_arg
      have hLHS : Real.exp (-(Real.log (n : ℝ) / 2) - Real.log 2) = 1 / (2 * Real.sqrt (n : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
            ← Real.log_sqrt hn_pos.le, Real.exp_log hsqrt_pos]
        ring
      have hRHS : Real.exp (((n - 1 : ℕ) : ℝ) * Real.log (1 - t₁)) = (1 - t₁) ^ (n - 1) := by
        rw [Real.exp_nat_mul, Real.exp_log h1t_pos]
      linarith
    -- Step 5: `s₂(1) ≤ ε / (4 * √n)` so `s₁(1) - s₂(1) ≥ ε / (4 * √n)`
    have hs2_small : surplus Mn (apMech p₂) G₂ 1 ≤ ε / (4 * Real.sqrt (n : ℝ)) := by
      have hprod : (1 / (n : ℝ) + t₁) * Real.sqrt (n : ℝ) ≤
          1 / Real.sqrt (n : ℝ) + 2 / Real.sqrt (Real.sqrt (n : ℝ)) := by
        have h1 : (1 / (n : ℝ)) * Real.sqrt (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [hsq]
        have h2 : t₁ * Real.sqrt (n : ℝ) ≤ 2 / Real.sqrt (Real.sqrt (n : ℝ)) := by
          have ha : t₁ * Real.sqrt (n : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
            have hmul_t := mul_le_mul_of_nonneg_right hlt.le hsqrt_pos.le
            have hsimp : Real.log (n : ℝ) / (2 * (n : ℝ)) * Real.sqrt (n : ℝ) =
                Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [hsq]
            linarith only [hmul_t, hsimp]
          have hb : Real.log (n : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤ 2 / Real.sqrt (Real.sqrt (n : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) hssqrt_pos]
            have hss : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) :=
              Real.mul_self_sqrt hsqrt_pos.le
            nlinarith
          linarith
        linarith
      have hmul : (1 / (ε * fmin)) * (1 / (n : ℝ) + t₁) * Real.sqrt (n : ℝ) ≤ ε / 4 := by
        have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1 / (ε * fmin))
        linarith
      have h3 : (1 / (ε * fmin)) * (1 / (n : ℝ) + t₁) ≤ ε / (4 * Real.sqrt (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hgap1 : ε / (4 * Real.sqrt (n : ℝ)) ≤
        apSigma Mn (APParam.spa (1 - ε) h1ε0 h1ε1) p₂ θ 1 := by
      unfold apSigma
      have h1 : ε / (2 * Real.sqrt (n : ℝ)) ≤ ε * (1 - t₁) ^ (n - 1) := by
        have := mul_le_mul_of_nonneg_left hpow_ge hε0.le
        have hrew : ε * (1 / (2 * Real.sqrt (n : ℝ))) = ε / (2 * Real.sqrt (n : ℝ)) := by ring
        linarith
      have h2 : ε / (2 * Real.sqrt (n : ℝ)) - ε / (4 * Real.sqrt (n : ℝ)) =
          ε / (4 * Real.sqrt (n : ℝ)) := by ring
      linarith
    -- Step 6: On `(1 - δ, 1)` with `δ = ε / (4 * √n) < ε`, `apSigma > 0`, forcing `t₁ ≥ fmin * δ`!
    set δ := ε / (4 * Real.sqrt (n : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have h1δ_gt_1ε : 1 - ε < 1 - δ := by linarith
    have h1δ_gt_a : M.a < 1 - δ := lt_trans h1ε_gt_a h1δ_gt_1ε
    have hσ_pos : ∀ v ∈ Ioo (1 - δ) 1, 0 < apSigma Mn (APParam.spa (1 - ε) h1ε0 h1ε1) p₂ θ v := by
      intro v hv
      have hsub := apSigma_sub Mn (APParam.spa (1 - ε) h1ε0 h1ε1) p₂ θ hv.2.le le_rfl
      have hdiff_le : ∫ t in v..1,
          (alloc Mn (apMech (APParam.spa (1 - ε) h1ε0 h1ε1)) G₁ t - alloc Mn (apMech p₂) G₂ t) ≤ 1 - v := by
        have hc : ∫ _ in v..1, (1 : ℝ) = 1 - v := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        rw [← hc]
        apply intervalIntegral.integral_mono_on hv.2.le
          ((alloc_intervalIntegrable Mn _ G₁ (vs_effDist_monotoneOn θ 0) (fun _ h => effDist_nonneg θ 0 h)
              hv.2.le le_rfl).sub
            (alloc_intervalIntegrable Mn _ G₂ hG2_mono hG2_nn hv.2.le le_rfl))
          intervalIntegrable_const
        intro t ht
        have ha1 := alloc_le_one Mn (apMech (APParam.spa (1 - ε) h1ε0 h1ε1)) G₁
          (fun _ h => effDist_nonneg θ 0 h) (fun _ h => effDist_le_one θ 0 h) ht.2
        have ha2 := alloc_nonneg Mn (apMech p₂) G₂ hG2_nn ht.2
        linarith only [ha1, ha2]
      linarith only [hsub, hdiff_le, hgap1, hv.1]
    have hfull := duopoly_ap_effDist_full_of_sigma_pos Mn hm (APParam.spa (1 - ε) h1ε0 h1ε1) p₂
      hSR (by linarith : 1 - δ ≤ 1) le_rfl hσ_pos
    rw [vs_effDist_one, Mn.hF_1] at hfull
    change 1 - effDist Mn θ 0 (1 - δ) = 1 - M.F (1 - δ) at hfull
    have hFgap : fmin * δ ≤ 1 - M.F (1 - δ) := by
      have h1δ_le1 : 1 - δ ≤ 1 := by linarith only [hδ_pos]
      have h1 : M.F 1 - M.F (1 - δ) = ∫ u in (1 - δ)..1, M.f u :=
        M.F_sub_eq_integral h1δ_gt_a.le h1δ_le1 le_rfl
      rw [M.hF_1] at h1; rw [h1]
      have hc : ∫ _ in (1 - δ)..1, fmin = fmin * δ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      exact intervalIntegral.integral_mono_on h1δ_le1 intervalIntegrable_const
        ((M.hf_cont.mono (by rw [uIcc_of_le h1δ_le1]; exact Icc_subset_Icc h1δ_gt_a.le le_rfl)).intervalIntegrable)
        (fun u hu => hf_lo u ⟨h1δ_gt_a.le.trans hu.1, hu.2⟩)
    have ht1_ge : fmin * δ ≤ t₁ := by
      have h1δ_le1 : 1 - δ ≤ 1 := by linarith only [hδ_pos]
      have hmono := vs_effDist_monotoneOn θ 0 h1ε1 h1δ_le1 h1δ_gt_1ε.le
      dsimp [t₁]; linarith only [hfull, hFgap, hmono]
    -- Contradiction: `t₁ < log n / (2 n) ≤ 2 / (√n * √√n) < fmin * ε / (4 √n) = fmin * δ`!
    have hlog_lt_fδ : Real.log (n : ℝ) / (2 * (n : ℝ)) < fmin * δ := by
      have h1 : Real.log (n : ℝ) / (2 * (n : ℝ)) ≤ 2 / (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hns : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hss : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) :=
          Real.mul_self_sqrt hsqrt_pos.le
        calc Real.log (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))
            ≤ (4 * Real.sqrt (Real.sqrt (n : ℝ))) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hlog_bd (mul_pos hsqrt_pos hssqrt_pos).le
          _ = 4 * Real.sqrt (n : ℝ) * (Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ))) := by ring
          _ = 4 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hss]; ring
          _ = 2 * (2 * (n : ℝ)) := by rw [hns]; ring
      have h2 : 2 / (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) < fmin * δ := by
        have heq1 : 2 / (Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) =
            (2 / Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) := by ring
        have heq2 : fmin * δ = (fmin * ε / 4) / Real.sqrt (n : ℝ) := by dsimp [δ]; ring
        rw [heq1, heq2]
        exact div_lt_div_of_pos_right hcond4 hsqrt_pos
      linarith only [h1, h2]
    linarith only [ht1_ge, hlt, hlog_lt_fδ]
  -- Part 2: Revenue lower bound from `t₁ ≥ log n / (2 n)`
  refine ⟨htraffic, ?_⟩
  let θ := (exists_duopoly_ap_isSR Mn hm (APParam.spa (1 - ε) h1ε0 h1ε1) p₂).choose
  have hSR := (exists_duopoly_ap_isSR Mn hm (APParam.spa (1 - ε) h1ε0 h1ε1) p₂).choose_spec
  have ht1_ge := htraffic θ hSR
  rw [← apRev_eq_sellerRev Mn hm _ p₂ hSR]
  have hrev_ge := sellerRev_spa_ge_of_traffic Mn h1ε0 h1ε1 θ
  rw [hMn_n] at hrev_ge
  have hGpow_le : (effDist Mn θ 0 (1 - ε)) ^ n ≤ 1 / Real.sqrt (n : ℝ) := by
    set t₁ := 1 - effDist Mn θ 0 (1 - ε)
    have hG1_eq : effDist Mn θ 0 (1 - ε) = 1 - t₁ := by dsimp [t₁]; ring
    have hG1_nn' : 0 ≤ 1 - t₁ := by rw [← hG1_eq]; exact effDist_nonneg θ 0 h1ε1
    have h1 : 1 - t₁ ≤ Real.exp (-t₁) := by linarith [Real.add_one_le_exp (-t₁)]
    have h2 : (1 - t₁) ^ n ≤ (Real.exp (-t₁)) ^ n := pow_le_pow_left₀ hG1_nn' h1 n
    rw [← Real.exp_nat_mul] at h2
    have h3 : (n : ℝ) * (-t₁) ≤ -(Real.log (n : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left ht1_ge hn_pos.le
      have hsimp : (n : ℝ) * (Real.log (n : ℝ) / (2 * (n : ℝ))) = Real.log (n : ℝ) / 2 := by
        field_simp [hn_pos.ne']
      linarith
    have h4 : Real.exp ((n : ℝ) * (-t₁)) ≤ Real.exp (-(Real.log (n : ℝ) / 2)) :=
      Real.exp_le_exp.mpr h3
    have h5 : Real.exp (-(Real.log (n : ℝ) / 2)) = 1 / Real.sqrt (n : ℝ) := by
      rw [Real.exp_neg, ← Real.log_sqrt hn_pos.le, Real.exp_log hsqrt_pos, one_div]
    rw [hG1_eq]; linarith
  have hfinal : (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) ≤ (1 - ε) * (1 - (effDist Mn θ 0 (1 - ε)) ^ n) :=
    mul_le_mul_of_nonneg_left (by linarith) h1ε0
  exact hfinal.trans hrev_ge

/-- **Theorem 7(ii), Part A (`thm_mixed_largen_convergence`)**:
For any base duopoly market `M` (`hm : M.m = 2`) and any sequence of symmetric mixed asking-price
equilibria `σ : ℕ → ProbabilityMeasure APParam` of `(M.br_atN n)` (for `n ≥ 2`), as `n → ∞`:
`mixedAPRev → 1`, `mixedAPBS → 0`, and `mixedAPWelfare → 2`. -/
theorem thm_mixed_largen_convergence (M : Market) (hm : M.m = 2)
    (σ : ℕ → ProbabilityMeasure APParam)
    (hσ : ∀ n ≥ 2, IsSymMixedAPEq (M.br_atN n) hm (σ n)) :
    Tendsto (fun n => mixedAPRev (M.br_atN n) hm (σ n)) atTop (𝓝 1) ∧
    Tendsto (fun n => mixedAPBS (M.br_atN n) hm (σ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => mixedAPWelfare (M.br_atN n) hm (σ n)) atTop (𝓝 2) := by
  have hRev : Tendsto (fun n => mixedAPRev (M.br_atN n) hm (σ n)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε := min ((1 - M.a) / 2) (η / 2)
    have hε0 : 0 < ε := lt_min (by linarith [M.ha1]) (by linarith)
    have hε1 : ε < 1 - M.a := lt_of_le_of_lt (min_le_left _ _) (by linarith [M.ha1])
    have hε_η : ε ≤ η / 2 := min_le_right _ _
    have h1ε0 : 0 ≤ 1 - ε := by linarith [M.ha0]
    have h1ε1 : 1 - ε ≤ 1 := by linarith
    obtain ⟨N₁, hN₁_2, hbd⟩ := apRev_spa_high_lower_bound M hm hε0 hε1 h1ε0 h1ε1
    have hsqrt_lim : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hev := (eventually_ge_atTop N₁).and (hsqrt_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 2)))
    filter_upwards [hev] with n ⟨hn1, hn_sq⟩
    have hn2 : 2 ≤ n := le_trans hN₁_2 hn1
    let p_dev := APParam.spa (1 - ε) h1ε0 h1ε1
    have heq_n := hσ n hn2 p_dev
    have hlb : (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) ≤
        ∫ p₂, apRev (M.br_atN n) hm p_dev p₂ ∂(σ n : Measure APParam) := by
      have hi_dev : Integrable (fun p₂ : APParam => apRev (M.br_atN n) hm p_dev p₂) (σ n : Measure APParam) := by
        have hcont : Continuous (fun p₂ : APParam => apRev (M.br_atN n) hm p_dev p₂) := by
          change Continuous ((fun q : APParam × APParam => apRev (M.br_atN n) hm q.1 q.2) ∘ fun p₂ => (p_dev, p₂))
          exact (apRev_continuous (M.br_atN n) hm).comp (continuous_const.prodMk continuous_id)
        exact continuous_integrable_of_compact hcont
      have hmono : (∫ _ : APParam, (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) ∂(σ n : Measure APParam)) ≤
          ∫ p₂ : APParam, apRev (M.br_atN n) hm p_dev p₂ ∂(σ n : Measure APParam) :=
        integral_mono (integrable_const _) hi_dev (fun p₂ => (hbd n hn1 p₂).2)
      have hconst : ∫ _ : APParam, (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) ∂(σ n : Measure APParam) =
          (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) := by
        simp [Measure.real, measure_univ]
      linarith only [hmono, hconst]
    have hge : (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) ≤ mixedAPRev (M.br_atN n) hm (σ n) :=
      hlb.trans heq_n
    have hle : mixedAPRev (M.br_atN n) hm (σ n) ≤ 1 := mixedAPRev_le_one (M.br_atN n) hm (σ n)
    have hstrict : 1 - η < (1 - ε) * (1 - 1 / Real.sqrt (n : ℝ)) := by
      have hsq_nn : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
      nlinarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hBS : Tendsto (fun n => mixedAPBS (M.br_atN n) hm (σ n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (show Tendsto (fun n => 2 - 2 * mixedAPRev (M.br_atN n) hm (σ n)) atTop (𝓝 0) by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hRev.const_mul 2))
      (fun n => mixedAPBS_nonneg (M.br_atN n) hm (σ n))
      (fun n => by linarith [mixedAP_accounting (M.br_atN n) hm (σ n),
        mixedAPWelfare_le_two (M.br_atN n) hm (σ n)])
  have hW : Tendsto (fun n => mixedAPWelfare (M.br_atN n) hm (σ n)) atTop (𝓝 2) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => 2 * mixedAPRev (M.br_atN n) hm (σ n)) atTop (𝓝 2) by
        simpa using hRev.const_mul 2)
      tendsto_const_nhds
      (fun n => by linarith [mixedAP_accounting (M.br_atN n) hm (σ n),
        mixedAPBS_nonneg (M.br_atN n) hm (σ n)])
      (fun n => mixedAPWelfare_le_two (M.br_atN n) hm (σ n))
  exact ⟨hRev, hBS, hW⟩

end LargeNConvergence

/-! ### Section 3: Part B — Persistent Bottom Support at `a = 0` -/

section BottomSupport

/-- Lowest nonnegative root of duopoly Cournot marginal revenue:
`v₂^{inf} := inf {v ∈ [0, 1] : ψ₂(v) ≥ 0}`. -/
noncomputable def v2Inf (M : Market) : ℝ :=
  sInf {v ∈ Icc (0 : ℝ) 1 | 0 ≤ M.psi v}

/-- When `M.m = 2` and `M.a = 0`, `v2Inf M ∈ (0, 1)`. -/
theorem v2Inf_mem_Ioo (M : Market) (hm : M.m = 2) (ha : M.a = 0) :
    0 < v2Inf M ∧ v2Inf M < 1 := by
  let S : Set ℝ := {v ∈ Icc (0 : ℝ) 1 | 0 ≤ M.psi v}
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨right_mem_Icc.mpr zero_le_one, ?_⟩
    unfold Market.psi; rw [M.hF_1]; norm_num
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hv => hv.1.1⟩
  have hpsi_cont : ContinuousOn M.psi (Icc 0 1) := by
    have hF : ContinuousOn M.F (Icc 0 1) := by simpa [ha] using M.F_continuousOn
    have hf : ContinuousOn M.f (Icc 0 1) := by simpa [ha] using M.hf_cont
    unfold Market.psi
    exact continuousOn_id.sub
      ((continuousOn_const.sub hF).div (continuousOn_const.mul hf) fun v hv =>
        mul_ne_zero M.m_pos_real.ne' (M.hf_pos v (by simp [ha, hv])).ne')
  have hpsi0_neg : M.psi 0 < 0 := by
    unfold Market.psi
    have hF0 : M.F 0 = 0 := by simpa [ha] using M.hF_a
    have hf0 : 0 < M.f 0 := M.hf_pos 0 (by simp [ha])
    rw [hF0, hm]; push_cast; norm_num; positivity
  constructor
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hpsi_cont 0 (left_mem_Icc.mpr zero_le_one)) ((-M.psi 0) / 2) (by linarith)
    set δ' := min (δ / 2) (1 / 2)
    have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
    have hlb : ∀ v ∈ S, δ' ≤ v := by
      intro v hv
      by_contra hlt; push Not at hlt
      have hd : dist v 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1.1]
        linarith [min_le_left (δ / 2) (1 / 2)]
      have hb := hball hv.1 hd
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).2, hv.2]
    exact lt_of_lt_of_le hδ'_pos (le_csInf hS_ne hlb)
  · have hpsi1 : M.psi 1 = 1 := by unfold Market.psi; rw [M.hF_1]; norm_num
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hpsi_cont 1 (right_mem_Icc.mpr zero_le_one)) (1 / 2) (by norm_num)
    set v₁ := max (1 - δ / 2) (1 / 2)
    have hv1_lt1 : v₁ < 1 := max_lt (by linarith) (by norm_num)
    have hv1_cc : v₁ ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) (le_max_right _ _), hv1_lt1.le⟩
    have hd : dist v₁ 1 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv1_lt1.le)]
      linarith [le_max_left (1 - δ / 2) (1 / 2)]
    have hb := hball hv1_cc hd
    rw [Real.dist_eq, hpsi1] at hb
    have hv1_mem : v₁ ∈ S := ⟨hv1_cc, by linarith [(abs_lt.mp hb).1]⟩
    exact lt_of_le_of_lt (csInf_le hS_bdd hv1_mem) hv1_lt1

/-- Strictly negative Cournot marginal revenue `M.psi v < 0` on `[0, v2Inf M)`. -/
lemma psi_neg_of_lt_v2Inf (M : Market) (hm : M.m = 2) (ha : M.a = 0)
    {v : ℝ} (hv0 : 0 ≤ v) (hv : v < v2Inf M) : M.psi v < 0 := by
  by_contra hge; push Not at hge
  have hv1 : v ≤ 1 := hv.le.trans (v2Inf_mem_Ioo M hm ha).2.le
  have hbdd : BddBelow {u ∈ Icc (0 : ℝ) 1 | 0 ≤ M.psi u} := ⟨0, fun _ hu => hu.1.1⟩
  have hle : v2Inf M ≤ v := csInf_le hbdd ⟨⟨hv0, hv1⟩, hge⟩
  linarith

/-! #### Step B1: Cutoff, Exact Revenue, Derivative, and Monotone Gain on `[ε₁, ε₂]` -/

/-- Pooled + auction surplus integral `P(w; p₂)` of seller 1 (at `apMech p₂`) up to cutoff `w ≥ p₂.β`. -/
noncomputable def apPoolP (M : Market) (p₂ : APParam) (n : ℕ) (w : ℝ) : ℝ :=
  (p₂.β - p₂.r) * poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) +
    ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1)

/-- Derivative weight `Q(w; p₂) = -∂P/∂q_w` for `apPoolP`. -/
noncomputable def apPoolQ (M : Market) (p₂ : APParam) (n : ℕ) (w : ℝ) : ℝ :=
  (p₂.β - p₂.r) *
    (∑ j ∈ Finset.range (n - 1),
      ((1 - M.F w) / 2 + M.F p₂.r) ^ j * ((1 - M.F w) / 2 + M.F p₂.β) ^ (n - 2 - j)) +
  ((n : ℝ) - 1) * ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2)

/-- Cutoff indifference residual for `(SPA(r), apMech p₂)` with `p₂.β < r < w < 1`. -/
noncomputable def apCutoffPhi (M : Market) (p₂ : APParam) (r : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  apPoolP M p₂ n w - (w - r) * br_Ah M w ^ (n - 1)

/-- Seller 0's revenue for `(SPA(r(w)), apMech p₂)` expressed directly as a function of cutoff `w`. -/
noncomputable def apSpaRevOfW (M : Market) (p₂ : APParam) (n : ℕ) (w : ℝ) : ℝ :=
  1 - w * br_Ah M w ^ n - (n : ℝ) * ((1 - M.F w) / 2) * apPoolP M p₂ n w -
    ∫ v in w..1, ((n : ℝ) * br_Ah M v ^ (n - 1) - ((n : ℝ) - 1) * br_Ah M v ^ n)

/-- For `p₂.β < r < w < 1` solving `apCutoffPhi M p₂ r n w = 0`, `swapVisit (asymBaseVisit w)`
is `IsSR` for `(SPA(r), apMech p₂)` and seller 0's revenue equals `apSpaRevOfW M p₂ n w`. -/
private lemma spa_ap_isSR_of_cutoff (M : Market) (hm : M.m = 2) (ha : M.a = 0)
    {n : ℕ} (hn : 2 ≤ n) (p₂ : APParam) {r w : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hβr : p₂.β < r) (hrw : r < w) (hw1 : w < 1)
    (hphi : apCutoffPhi M p₂ r n w = 0) :
    let Mn := M.br_atN n
    IsSR Mn (duopolyAPProfile Mn hm (APParam.spa r hr0 hr1.le) p₂)
      (swapVisit Mn hm (asymBaseVisit Mn w)) ∧
    apRev Mn hm (APParam.spa r hr0 hr1.le) p₂ = apSpaRevOfW M p₂ n w := by
  intro Mn
  have hMn_m : Mn.m = 2 := hm
  have hMn_n : Mn.n = n := M.br_atN_n hn
  have hMn_a : Mn.a = 0 := ha
  have hw0 : 0 ≤ w := hr0.trans hrw.le
  set θ := swapVisit Mn hm (asymBaseVisit Mn w)
  have hG0 : ∀ v ∈ Icc (0 : ℝ) 1, effDist Mn θ 0 v = if v ≤ w then br_Ah M w else br_Ah M v := by
    intro v hv
    have hsw := effDist_swapVisit_zero Mn hMn_m (asymBaseVisit Mn w) v
    have hbr := (br_effDist_asymBase Mn hMn_m hw0 hw1.le hv.1 hv.2).2 (rivalIdx Mn) (rivalIdx_ne_seller0 Mn)
    exact hsw.trans hbr
  have hG1 : ∀ v ∈ Icc (0 : ℝ) 1,
      effDist Mn θ (rivalIdx Mn) v = if v ≤ w then (1 - M.F w) / 2 + M.F v else br_Ah M v := by
    intro v hv
    have hsw := effDist_swapVisit_rival Mn hMn_m (asymBaseVisit Mn w) v
    have hbr := (br_effDist_asymBase Mn hMn_m hw0 hw1.le hv.1 hv.2).1
    rw [seller0_eq_zero] at hbr
    exact hsw.trans hbr
  have hbal : apPoolP M p₂ n w = (w - r) * br_Ah M w ^ (n - 1) := by
    unfold apCutoffPhi at hphi; linarith
  have hG0_mono := vs_effDist_monotoneOn θ 0
  have hG0_nn : ∀ v ≤ 1, 0 ≤ effDist Mn θ 0 v := fun v hv => effDist_nonneg θ 0 hv
  have hG1_mono := vs_effDist_monotoneOn θ (rivalIdx Mn)
  have hG1_nn : ∀ v ≤ 1, 0 ≤ effDist Mn θ (rivalIdx Mn) v := fun v hv => effDist_nonneg θ (rivalIdx Mn) hv
  have hFc : ContinuousOn M.F (Icc 0 1) := by simpa [ha] using M.F_continuousOn
  have hAc : ContinuousOn (br_Ah M) (Icc 0 1) := by
    unfold br_Ah; exact (continuousOn_const.add hFc).div_const 2
  -- Compute `s₀` on `[r, w]` and `[w, 1]`
  have hs0_rw : ∀ v ∈ Icc r w,
      surplus Mn (apMech (APParam.spa r hr0 hr1.le)) (effDist Mn θ 0) v =
        (v - r) * br_Ah M w ^ (n - 1) := by
    intro v hv
    have hsp := surplus_apMech_ge_β Mn (APParam.spa r hr0 hr1.le) (effDist Mn θ 0) hG0_mono hG0_nn
      (by rw [APParam.spa_β]; exact hv.1) (hv.2.trans hw1.le)
    rw [APParam.spa_r, APParam.spa_β, sub_self, zero_mul, zero_add, hMn_n] at hsp
    rw [hsp]
    have hc : ∫ u in r..v, effDist Mn θ 0 u ^ (n - 1) = ∫ _ in r..v, br_Ah M w ^ (n - 1) := by
      apply intervalIntegral.integral_congr; intro u hu
      rw [uIcc_of_le hv.1] at hu; dsimp only
      rw [hG0 u ⟨hr0.trans hu.1, (hu.2.trans hv.2).trans hw1.le⟩, ite_eq_left (hu.2.trans hv.2)]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
  have hs0_w1 : ∀ v ∈ Icc w 1,
      surplus Mn (apMech (APParam.spa r hr0 hr1.le)) (effDist Mn θ 0) v =
        (w - r) * br_Ah M w ^ (n - 1) + ∫ u in w..v, br_Ah M u ^ (n - 1) := by
    intro v hv
    have hsub := surplus_sub Mn (apMech (APParam.spa r hr0 hr1.le)) (effDist Mn θ 0)
      hG0_mono hG0_nn hw1.le hv.2
    rw [hs0_rw w ⟨hrw.le, le_rfl⟩] at hsub
    have hint : ∫ u in w..v, alloc Mn (apMech (APParam.spa r hr0 hr1.le)) (effDist Mn θ 0) u =
        ∫ u in w..v, br_Ah M u ^ (n - 1) := by
      apply intervalIntegral_congr_Ioo hv.1; intro u hu
      rw [alloc_apMech_ge_β Mn (APParam.spa r hr0 hr1.le) _ (by rw [APParam.spa_β]; exact hrw.le.trans hu.1.le),
          hMn_n, hG0 u ⟨hw0.trans hu.1.le, hu.2.le.trans hv.2⟩, ite_eq_right (not_le.mpr hu.1)]
    linarith
  -- Compute `s₁` on `[p₂.β, w]` and `[w, 1]`
  have hs1_βw : ∀ v ∈ Icc p₂.β w,
      surplus Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) v =
        (p₂.β - p₂.r) * poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) +
        ∫ u in p₂.β..v, ((1 - M.F w) / 2 + M.F u) ^ (n - 1) := by
    intro v hv
    have hsp := surplus_apMech_ge_β Mn p₂ (effDist Mn θ (rivalIdx Mn)) hG1_mono hG1_nn
      hv.1 (hv.2.trans hw1.le)
    rw [hMn_n, hG1 p₂.r ⟨p₂.hr0, p₂.hr1⟩, ite_eq_left (p₂.hrβ.trans (hβr.trans hrw).le),
        hG1 p₂.β ⟨p₂.hβ0, p₂.hβ1⟩, ite_eq_left (hβr.trans hrw).le] at hsp
    rw [hsp]; congr 1
    apply intervalIntegral.integral_congr; intro u hu
    rw [uIcc_of_le hv.1] at hu; dsimp only
    rw [hG1 u ⟨p₂.hβ0.trans hu.1, (hu.2.trans hv.2).trans hw1.le⟩, ite_eq_left (hu.2.trans hv.2)]
  have hs1_w : surplus Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) w = (w - r) * br_Ah M w ^ (n - 1) := by
    rw [hs1_βw w ⟨(hβr.trans hrw).le, le_rfl⟩]; exact hbal
  have hs1_w1 : ∀ v ∈ Icc w 1,
      surplus Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) v =
        (w - r) * br_Ah M w ^ (n - 1) + ∫ u in w..v, br_Ah M u ^ (n - 1) := by
    intro v hv
    have hsub := surplus_sub Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) hG1_mono hG1_nn hw1.le hv.2
    rw [hs1_w] at hsub
    have hint : ∫ u in w..v, alloc Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) u =
        ∫ u in w..v, br_Ah M u ^ (n - 1) := by
      apply intervalIntegral_congr_Ioo hv.1; intro u hu
      rw [alloc_apMech_ge_β Mn p₂ _ ((hβr.trans hrw).le.trans hu.1.le),
          hMn_n, hG1 u ⟨hw0.trans hu.1.le, hu.2.le.trans hv.2⟩, ite_eq_right (not_le.mpr hu.1)]
    linarith
  -- Step 1: Verify `IsSR`
  have hSR : IsSR Mn (duopolyAPProfile Mn hm (APParam.spa r hr0 hr1.le) p₂) θ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
    have hv01 : v ∈ Icc (0 : ℝ) 1 := by simpa [hMn_a] using hv
    have hprof0 : duopolyAPProfile Mn hm (APParam.spa r hr0 hr1.le) p₂ 0 =
        apMech (APParam.spa r hr0 hr1.le) := by simp [duopolyAPProfile]
    have hprof1 : duopolyAPProfile Mn hm (APParam.spa r hr0 hr1.le) p₂ (rivalIdx Mn) = apMech p₂ := by
      simp [duopolyAPProfile, rivalIdx_ne_zero Mn]
    rcases fin_eq_zero_or_rivalIdx Mn hm j with rfl | rfl <;>
      rcases fin_eq_zero_or_rivalIdx Mn hm k with rfl | rfl
    · exact le_rfl
    · rw [hprof0, hprof1]
      have hvw : w < v := by
        by_contra hle; push Not at hle
        have hθ0 : θ.θ 0 v = 0 := by
          dsimp only [θ, swapVisit]; rw [ite_eq_left rfl]
          unfold asymBaseVisit; rw [br_visit_rival Mn hMn_m _ _ _ _ (rivalIdx_ne_seller0 Mn), ite_eq_left hle]
          ring
        linarith
      rw [hs0_w1 v ⟨hvw.le, hv01.2⟩, hs1_w1 v ⟨hvw.le, hv01.2⟩]
    · rw [hprof0, hprof1]
      rcases le_or_gt v r with hvr | hrv
      · rw [surplus_zero_of_le_r Mn _ _ hv01.1 (by rw [apMech_r, APParam.spa_r]; exact hvr)]
        exact intervalIntegral.integral_nonneg hv01.1 fun u hu =>
          alloc_nonneg Mn _ _ hG1_nn (hu.2.trans hv01.2)
      · rcases le_or_gt v w with hvw | hwv
        · rw [hs0_rw v ⟨hrv.le, hvw⟩]
          have h1 := hs1_βw v ⟨(hβr.trans hrv).le, hvw⟩
          have h2 := hs1_βw w ⟨(hβr.trans hrw).le, le_rfl⟩
          have hFLc : ContinuousOn (fun u => ((1 - M.F w) / 2 + M.F u) ^ (n - 1)) (Icc 0 1) :=
            (continuousOn_const.add hFc).pow (n - 1)
          have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((hFLc.mono (by rw [uIcc_of_le (hβr.trans hrv).le]; exact Icc_subset_Icc p₂.hβ0 hv01.2)).intervalIntegrable)
            ((hFLc.mono (by rw [uIcc_of_le hvw]; exact Icc_subset_Icc hv01.1 hw1.le)).intervalIntegrable)
          have hle_int : ∫ u in v..w, ((1 - M.F w) / 2 + M.F u) ^ (n - 1) ≤ (w - v) * br_Ah M w ^ (n - 1) := by
            have hc : ∫ _ in v..w, br_Ah M w ^ (n - 1) = (w - v) * br_Ah M w ^ (n - 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
            rw [← hc]
            apply intervalIntegral.integral_mono_on hvw
              ((hFLc.mono (by rw [uIcc_of_le hvw]; exact Icc_subset_Icc hv01.1 hw1.le)).intervalIntegrable)
              intervalIntegrable_const
            intro u hu
            have hFw_le1 := (M.F_mem_Icc (by simpa [ha] using (⟨hw0, hw1.le⟩ : w ∈ Icc (0 : ℝ) 1))).2
            have hFu_nn := (M.F_mem_Icc (by simpa [ha] using (⟨hv01.1.trans hu.1, hu.2.trans hw1.le⟩ : u ∈ Icc (0 : ℝ) 1))).1
            have hFu_le := M.F_monotoneOn_Iic (hu.2.trans hw1.le) hw1.le hu.2
            exact pow_le_pow_left₀ (by linarith) (by unfold br_Ah; linarith) _
          have hs1_eq_w : surplus Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) w = (w - r) * br_Ah M w ^ (n - 1) := hs1_w
          linarith only [h1, h2, hsp, hle_int, hs1_eq_w]
        · rw [hs0_w1 v ⟨hwv.le, hv01.2⟩, hs1_w1 v ⟨hwv.le, hv01.2⟩]
    · exact le_rfl
  -- Step 2: Evaluate `apRev` via `apRevFormula`
  refine ⟨hSR, ?_⟩
  rw [← apRev_eq_sellerRev Mn hm _ p₂ hSR, sellerRev_apMech]
  unfold apRevFormula apSpaRevOfW
  rw [APParam.spa_r, APParam.spa_β, hMn_n]
  simp only [sub_self, zero_mul, mul_zero, zero_add]
  rw [hG0 r ⟨hr0, hr1.le⟩, ite_eq_left hrw.le]
  let hfun : ℝ → ℝ := fun v =>
    (n : ℝ) * effDist Mn θ 0 v ^ (n - 1) - ((n : ℝ) - 1) * effDist Mn θ 0 v ^ n
  have hcont_h : ContinuousOn hfun (Icc 0 1) :=
    ((continuousOn_const.mul ((effDist_continuousOn θ 0).pow _)).sub
      (continuousOn_const.mul ((effDist_continuousOn θ 0).pow _))).mono (fun _ hv => hv.2)
  have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_h.mono (by rw [uIcc_of_le hrw.le]; exact Icc_subset_Icc hr0 hw1.le)).intervalIntegrable)
    ((hcont_h.mono (by rw [uIcc_of_le hw1.le]; exact Icc_subset_Icc hw0 le_rfl)).intervalIntegrable)
  have hP_lo : ∫ v in r..w, hfun v =
      (w - r) * ((n : ℝ) * br_Ah M w ^ (n - 1) - ((n : ℝ) - 1) * br_Ah M w ^ n) := by
    have hc : ∫ v in r..w, hfun v =
        ∫ _ in r..w, ((n : ℝ) * br_Ah M w ^ (n - 1) - ((n : ℝ) - 1) * br_Ah M w ^ n) := by
      apply intervalIntegral.integral_congr; intro v hv
      rw [uIcc_of_le hrw.le] at hv; dsimp only [hfun]
      rw [hG0 v ⟨hr0.trans hv.1, hv.2.trans hw1.le⟩, ite_eq_left hv.2]
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
  have hP_hi : ∫ v in w..1, hfun v =
      ∫ v in w..1, ((n : ℝ) * br_Ah M v ^ (n - 1) - ((n : ℝ) - 1) * br_Ah M v ^ n) := by
    apply intervalIntegral_congr_Ioo hw1.le; intro v hv
    dsimp only [hfun]
    rw [hG0 v ⟨hw0.trans hv.1.le, hv.2.le⟩, ite_eq_right (not_le.mpr hv.1)]
  have hA_pow : br_Ah M w ^ n = br_Ah M w * br_Ah M w ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h1A : 1 - br_Ah M w = (1 - M.F w) / 2 := by unfold br_Ah; ring
  change 1 - r * br_Ah M w ^ n - ∫ v in r..1, hfun v = _
  rw [← hsp, hP_lo, hP_hi, hbal]
  have hid : -r * br_Ah M w ^ n - (w - r) * ((n : ℝ) * br_Ah M w ^ (n - 1) - ((n : ℝ) - 1) * br_Ah M w ^ n) =
      -w * br_Ah M w ^ n - (n : ℝ) * (1 - br_Ah M w) * ((w - r) * br_Ah M w ^ (n - 1)) := by
    rw [hA_pow]; ring
  rw [← h1A]; linarith only [hid]

/-- Exact derivative of the shifted pool average `x ↦ poolAvg n (x + a) (x + b)`:
`d/dx [poolAvg n (x + a) (x + b)] = ∑_{j=0}^{n-2} (x + a)^j * (x + b)^(n - 2 - j)`. -/
private lemma poolAvg_shift_hasDerivAt {n : ℕ} (hn : 2 ≤ n) (a b t : ℝ) :
    HasDerivAt (fun x => poolAvg n (x + a) (x + b))
      (∑ j ∈ Finset.range (n - 1), (t + a) ^ j * (t + b) ^ (n - 2 - j)) t := by
  have heq : (fun x => poolAvg n (x + a) (x + b)) =
      fun x => (∑ k ∈ Finset.range n, (x + a) ^ k * (x + b) ^ (n - 1 - k)) / (n : ℝ) := by
    ext x; exact poolAvg_eq_sum n (by omega) (x + a) (x + b)
  rw [heq]
  have hterm : ∀ k ∈ Finset.range n,
      HasDerivAt (fun x => (x + a) ^ k * (x + b) ^ (n - 1 - k))
        ((k : ℝ) * (t + a) ^ (k - 1) * (t + b) ^ (n - 1 - k) +
         (t + a) ^ k * (((n - 1 - k : ℕ) : ℝ) * (t + b) ^ (n - 1 - k - 1))) t := by
    intro k _
    have h1 : HasDerivAt (fun x => (x + a) ^ k) ((k : ℝ) * (t + a) ^ (k - 1)) t := by
      simpa using ((hasDerivAt_id t).add_const a).fun_pow k
    have h2 : HasDerivAt (fun x => (x + b) ^ (n - 1 - k))
        (((n - 1 - k : ℕ) : ℝ) * (t + b) ^ (n - 1 - k - 1)) t := by
      simpa using ((hasDerivAt_id t).add_const b).fun_pow (n - 1 - k)
    exact h1.fun_mul h2
  have hsum := (HasDerivAt.fun_sum hterm).div_const (n : ℝ)
  refine hsum.congr_deriv ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Finset.sum_add_distrib]
  have hS1 : ∑ k ∈ Finset.range n, (k : ℝ) * (t + a) ^ (k - 1) * (t + b) ^ (n - 1 - k) =
      ∑ j ∈ Finset.range (n - 1), ((j + 1 : ℕ) : ℝ) * (t + a) ^ j * (t + b) ^ (n - 2 - j) := by
    have hr : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    rw [hr, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs1 : j + 1 - 1 = j := by omega
    have hs2 : n - 1 - (j + 1) = n - 2 - j := by omega
    rw [hs1, hs2]
  have hS2 : ∑ k ∈ Finset.range n, (t + a) ^ k * (((n - 1 - k : ℕ) : ℝ) * (t + b) ^ (n - 1 - k - 1)) =
      ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ℝ) * (t + a) ^ j * (t + b) ^ (n - 2 - j) := by
    have hr : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
    rw [hr, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : n - 1 - j - 1 = n - 2 - j := by omega
    rw [hs]; ring
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  have hcomb : ∑ j ∈ Finset.range (n - 1),
      (((j + 1 : ℕ) : ℝ) * (t + a) ^ j * (t + b) ^ (n - 2 - j) +
       ((n - 1 - j : ℕ) : ℝ) * (t + a) ^ j * (t + b) ^ (n - 2 - j)) =
      (n : ℝ) * ∑ j ∈ Finset.range (n - 1), (t + a) ^ j * (t + b) ^ (n - 2 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hnat : (j + 1) + (n - 1 - j) = n := by omega
    have hreal : ((j + 1 : ℕ) : ℝ) + ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    linear_combination hreal * ((t + a) ^ j * (t + b) ^ (n - 2 - j))
  rw [hcomb, mul_div_cancel_left₀ _ hn_pos.ne']

/-- Binomial integral derivative helper:
`d/dw [∫_β^w ((1 - F w)/2 + F v)^(n-1) dv] = A(w)^(n-1) - (f(w)/2)*(n-1)*∫_β^w ((1 - F w)/2 + F v)^(n-2) dv`. -/
private lemma apFL_int_hasDerivAt (M : Market) (ha : M.a = 0) {n : ℕ} (hn : 2 ≤ n)
    {β w : ℝ} (hβ0 : 0 ≤ β) (hβw : β < w) (hw1 : w < 1) :
    HasDerivAt (fun t => ∫ v in β..t, ((1 - M.F t) / 2 + M.F v) ^ (n - 1))
      (br_Ah M w ^ (n - 1) - (M.f w / 2) * ((n : ℝ) - 1) *
        ∫ v in β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2)) w := by
  have hw0 : 0 < w := lt_of_le_of_lt hβ0 hβw
  have hw_oo : w ∈ Ioo M.a 1 := by simpa [ha] using (⟨hw0, hw1⟩ : w ∈ Ioo (0 : ℝ) 1)
  have hFc : ContinuousOn M.F (Icc 0 1) := by simpa [ha] using M.F_continuousOn
  have hq_d : HasDerivAt (fun t => (1 - M.F t) / 2) (-(M.f w / 2)) w := by
    have h := ((M.hF_deriv_open w hw_oo).const_sub (1 : ℝ)).div_const 2
    convert h using 1; ring
  have hterm_d : ∀ k ∈ Finset.range n,
      HasDerivAt (fun t => (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) *
          ∫ v in β..t, M.F v ^ (n - 1 - k))
        (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2))) *
          (∫ v in β..w, M.F v ^ (n - 1 - k)) +
         (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F w ^ (n - 1 - k)) w := by
    intro k _
    have h1 : HasDerivAt (fun t => ((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k)
        (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2)))) w :=
      (hq_d.fun_pow k).const_mul _
    have h2 : HasDerivAt (fun t => ∫ v in β..t, M.F v ^ (n - 1 - k)) (M.F w ^ (n - 1 - k)) w := by
      have hFk : ContinuousOn (fun v => M.F v ^ (n - 1 - k)) (Icc 0 1) := hFc.pow _
      apply intervalIntegral.integral_hasDerivAt_right
      · exact (hFk.mono (by rw [uIcc_of_le hβw.le]; exact Icc_subset_Icc hβ0 hw1.le)).intervalIntegrable
      · exact (hFk.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w ⟨hw0, hw1⟩
      · exact hFk.continuousAt (Icc_mem_nhds hw0 hw1)
    exact h1.fun_mul h2
  have hsum_d := HasDerivAt.fun_sum hterm_d
  have heq_nhds : (fun t => ∫ v in β..t, ((1 - M.F t) / 2 + M.F v) ^ (n - 1)) =ᶠ[𝓝 w]
      (fun t => ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) *
        ∫ v in β..t, M.F v ^ (n - 1 - k)) := by
    filter_upwards [Ioo_mem_nhds hβw hw1] with t ht
    have hbin : ∀ v, ((1 - M.F t) / 2 + M.F v) ^ (n - 1) =
        ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) * M.F v ^ (n - 1 - k) := by
      intro v; rw [add_pow, show n - 1 + 1 = n by omega]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    simp_rw [hbin]
    rw [intervalIntegral_finset_sum_local (Finset.range n)
      (f := fun k v => (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) * M.F v ^ (n - 1 - k))
      (fun k _ => (((hFc.pow (n - 1 - k)).mono
        (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc hβ0 ht.2.le)).intervalIntegrable).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [intervalIntegral.integral_const_mul]
  have hchoose_nat : ∀ m k, (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by
    intro m; induction m with
    | zero =>
      intro k; cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
    | succ m ih =>
      intro k; cases k with
      | zero => simp
      | succ k =>
        have h1 := ih k
        have h2 := ih (k + 1)
        have h3 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := Nat.choose_succ_succ m k
        rw [Nat.choose_succ_succ (m + 1) (k + 1), Nat.choose_succ_succ m k]
        simp only [Nat.succ_eq_add_one] at h1 h2 h3 ⊢
        nlinarith
  have hval : ∑ k ∈ Finset.range n,
      (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2))) *
          (∫ v in β..w, M.F v ^ (n - 1 - k)) +
       (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F w ^ (n - 1 - k)) =
      br_Ah M w ^ (n - 1) - (M.f w / 2) * ((n : ℝ) - 1) *
        ∫ v in β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) := by
    rw [Finset.sum_add_distrib]
    have hpart2 : ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F w ^ (n - 1 - k) =
        br_Ah M w ^ (n - 1) := by
      have hA : br_Ah M w = (1 - M.F w) / 2 + M.F w := by unfold br_Ah; ring
      rw [hA, add_pow, show n - 1 + 1 = n by omega]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    have hpart1 : ∑ k ∈ Finset.range n,
        (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2))) *
          (∫ v in β..w, M.F v ^ (n - 1 - k))) =
        -(M.f w / 2) * ((n : ℝ) - 1) * ∫ v in β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) := by
      have hbin2 : ∀ v, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) =
          ∑ j ∈ Finset.range (n - 1),
            (((n - 2).choose j : ℝ) * ((1 - M.F w) / 2) ^ j) * M.F v ^ (n - 2 - j) := by
        intro v; rw [add_pow, show n - 2 + 1 = n - 1 by omega]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      simp_rw [hbin2]
      rw [intervalIntegral_finset_sum_local (Finset.range (n - 1))
        (f := fun j v => (((n - 2).choose j : ℝ) * ((1 - M.F w) / 2) ^ j) * M.F v ^ (n - 2 - j))
        (fun j _ => (((hFc.pow (n - 2 - j)).mono
          (by rw [uIcc_of_le hβw.le]; exact Icc_subset_Icc hβ0 hw1.le)).intervalIntegrable).const_mul _)]
      simp_rw [intervalIntegral.integral_const_mul]
      have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
      rw [Finset.mul_sum, hrange, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hch : ((n - 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n : ℝ) - 1) * ((n - 2).choose j : ℝ) := by
        have hn1 : n - 1 = (n - 2) + 1 := by omega
        have hc := hchoose_nat (n - 2) j
        rw [← hn1] at hc
        have hR : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose j : ℝ) =
            ((n - 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hc; push_cast at this ⊢; linarith
        have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hn1c] at hR; linarith
      have hsub : n - 1 - (j + 1) = n - 2 - j := by omega
      have hj1 : j + 1 - 1 = j := by omega
      rw [hsub, hj1]
      calc ((n - 1).choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * ((1 - M.F w) / 2) ^ j * -(M.f w / 2)) *
            ∫ v in β..w, M.F v ^ (n - 2 - j)
          = (((n - 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
            (((1 - M.F w) / 2) ^ j * -(M.f w / 2) * ∫ v in β..w, M.F v ^ (n - 2 - j)) := by ring
        _ = (((n : ℝ) - 1) * ((n - 2).choose j : ℝ)) *
            (((1 - M.F w) / 2) ^ j * -(M.f w / 2) * ∫ v in β..w, M.F v ^ (n - 2 - j)) := by rw [hch]
        _ = -(M.f w / 2) * ((n : ℝ) - 1) *
            (((n - 2).choose j : ℝ) * ((1 - M.F w) / 2) ^ j * ∫ v in β..w, M.F v ^ (n - 2 - j)) := by ring
    rw [hpart1, hpart2]; ring
  rw [hval] at hsum_d
  exact hsum_d.congr_of_eventuallyEq heq_nhds

/-- Exact derivative of `apPoolP M p₂ n` at `w ∈ (p₂.β, 1)` when `M.a = 0`. -/
private lemma apPoolP_hasDerivAt (M : Market) (ha : M.a = 0) {n : ℕ} (hn : 2 ≤ n)
    (p₂ : APParam) {w : ℝ} (hβw : p₂.β < w) (hw1 : w < 1) :
    HasDerivAt (apPoolP M p₂ n)
      (br_Ah M w ^ (n - 1) - (M.f w / 2) * apPoolQ M p₂ n w) w := by
  have hw0 : 0 < w := lt_of_le_of_lt p₂.hβ0 hβw
  have hw_oo : w ∈ Ioo M.a 1 := by simpa [ha] using (⟨hw0, hw1⟩ : w ∈ Ioo (0 : ℝ) 1)
  have hq_d : HasDerivAt (fun t => (1 - M.F t) / 2) (-(M.f w / 2)) w := by
    have h := ((M.hF_deriv_open w hw_oo).const_sub (1 : ℝ)).div_const 2
    exact h.congr_deriv (by ring)
  have hP1 : HasDerivAt (fun t =>
      (p₂.β - p₂.r) * poolAvg n ((1 - M.F t) / 2 + M.F p₂.r) ((1 - M.F t) / 2 + M.F p₂.β))
      ((p₂.β - p₂.r) * ((∑ j ∈ Finset.range (n - 1),
        ((1 - M.F w) / 2 + M.F p₂.r) ^ j * ((1 - M.F w) / 2 + M.F p₂.β) ^ (n - 2 - j)) *
        (-(M.f w / 2)))) w :=
    (HasDerivAt.comp (h := fun t => (1 - M.F t) / 2) w
      (poolAvg_shift_hasDerivAt hn (M.F p₂.r) (M.F p₂.β) ((1 - M.F w) / 2)) hq_d).const_mul (p₂.β - p₂.r)
  have hP2 := apFL_int_hasDerivAt M ha hn p₂.hβ0 hβw hw1
  have hP12 : HasDerivAt (fun t =>
      (p₂.β - p₂.r) * poolAvg n ((1 - M.F t) / 2 + M.F p₂.r) ((1 - M.F t) / 2 + M.F p₂.β) +
      ∫ v in p₂.β..t, ((1 - M.F t) / 2 + M.F v) ^ (n - 1))
      ((p₂.β - p₂.r) * ((∑ j ∈ Finset.range (n - 1),
        ((1 - M.F w) / 2 + M.F p₂.r) ^ j * ((1 - M.F w) / 2 + M.F p₂.β) ^ (n - 2 - j)) *
        (-(M.f w / 2))) +
      (br_Ah M w ^ (n - 1) - (M.f w / 2) * ((n : ℝ) - 1) *
        ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2))) w := hP1.fun_add hP2
  change HasDerivAt (fun t =>
      (p₂.β - p₂.r) * poolAvg n ((1 - M.F t) / 2 + M.F p₂.r) ((1 - M.F t) / 2 + M.F p₂.β) +
      ∫ v in p₂.β..t, ((1 - M.F t) / 2 + M.F v) ^ (n - 1)) _ w
  exact hP12.congr_deriv (by unfold apPoolQ; ring)

/-- Exact derivative of `w ↦ apSpaRevOfW M p₂ n w`:
`dR/dw = n * (f(w)/2) * (q_w * Q(w; p₂) - (w * A(w)^(n-1) - P(w; p₂)))`. -/
private lemma apSpaRevOfW_hasDerivAt (M : Market) (ha : M.a = 0) {n : ℕ} (hn : 2 ≤ n)
    (p₂ : APParam) {w : ℝ} (hβw : p₂.β < w) (hw1 : w < 1) :
    HasDerivAt (apSpaRevOfW M p₂ n)
      ((n : ℝ) * (M.f w / 2) *
        (((1 - M.F w) / 2) * apPoolQ M p₂ n w - (w * br_Ah M w ^ (n - 1) - apPoolP M p₂ n w))) w := by
  have hw0 : 0 < w := lt_of_le_of_lt p₂.hβ0 hβw
  have hw_oo : w ∈ Ioo M.a 1 := by simpa [ha] using (⟨hw0, hw1⟩ : w ∈ Ioo (0 : ℝ) 1)
  have hFc : ContinuousOn M.F (Icc 0 1) := by simpa [ha] using M.F_continuousOn
  have hAc : ContinuousOn (br_Ah M) (Icc 0 1) := by
    unfold br_Ah; exact (continuousOn_const.add hFc).div_const 2
  have hA_d : HasDerivAt (br_Ah M) (M.f w / 2) w := by
    unfold br_Ah; simpa using ((M.hF_deriv_open w hw_oo).const_add (1 : ℝ)).div_const 2
  have hq_d : HasDerivAt (fun t => (1 - M.F t) / 2) (-(M.f w / 2)) w := by
    have h := ((M.hF_deriv_open w hw_oo).const_sub (1 : ℝ)).div_const 2
    convert h using 1; ring
  have hP_d := apPoolP_hasDerivAt M ha hn p₂ hβw hw1
  have hB : HasDerivAt (fun t => t * br_Ah M t ^ n)
      (1 * br_Ah M w ^ n + w * ((n : ℝ) * br_Ah M w ^ (n - 1) * (M.f w / 2))) w :=
    (hasDerivAt_id w).fun_mul (hA_d.fun_pow n)
  have hC : HasDerivAt (fun t => (n : ℝ) * ((1 - M.F t) / 2) * apPoolP M p₂ n t)
      (((n : ℝ) * (-(M.f w / 2))) * apPoolP M p₂ n w +
       ((n : ℝ) * ((1 - M.F w) / 2)) * (br_Ah M w ^ (n - 1) - (M.f w / 2) * apPoolQ M p₂ n w)) w :=
    (hq_d.const_mul (n : ℝ)).fun_mul hP_d
  let hfun : ℝ → ℝ := fun v => (n : ℝ) * br_Ah M v ^ (n - 1) - ((n : ℝ) - 1) * br_Ah M v ^ n
  have hh_cont : ContinuousOn hfun (Icc 0 1) :=
    (continuousOn_const.mul (hAc.pow (n - 1))).sub (continuousOn_const.mul (hAc.pow n))
  have hD : HasDerivAt (fun t => ∫ v in t..1, hfun v) (-hfun w) w := by
    have h1 : HasDerivAt (fun t => ∫ v in (1 : ℝ)..t, hfun v) (hfun w) w := by
      apply intervalIntegral.integral_hasDerivAt_right
      · exact (hh_cont.mono (by rw [uIcc_comm, uIcc_of_le hw1.le]; exact Icc_subset_Icc hw0.le le_rfl)).intervalIntegrable
      · exact (hh_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w ⟨hw0, hw1⟩
      · exact hh_cont.continuousAt (Icc_mem_nhds hw0 hw1)
    have heq : (fun t => ∫ v in t..1, hfun v) = fun t => -(∫ v in (1 : ℝ)..t, hfun v) := by
      ext t; exact intervalIntegral.integral_symm 1 t
    rw [heq]; exact h1.neg
  have hall := (((hasDerivAt_const w (1 : ℝ)).fun_sub hB).fun_sub hC).fun_sub hD
  refine hall.congr_deriv ?_
  have h1A : (1 - M.F w) / 2 = 1 - br_Ah M w := by unfold br_Ah; ring
  have hApow : br_Ah M w ^ n = br_Ah M w * br_Ah M w ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  dsimp only [hfun]
  rw [h1A, hApow]; ring

/-- Uniform cutoff existence on `[r, r + δ_w]` for `(SPA(r), apMech p₂)` with `p₂.β ≤ ε₀ < ε₁ ≤ r ≤ ε₂`. -/
private lemma apCutoff_exists_uniform (M : Market) (ha : M.a = 0)
    {ε₀ ε₁ ε₂ δ_w fmin : ℝ} (hε₀ : 0 < ε₀) (h01 : ε₀ < ε₁) (h12 : ε₁ < ε₂) (hδw : 0 < δ_w)
    (h2δ : ε₂ + δ_w < 1) (hfmin : 0 < fmin) (hf_lo : ∀ v ∈ Icc (0 : ℝ) 1, fmin ≤ M.f v)
    {n : ℕ} (hn : 2 ≤ n)
    (hsmall : (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) + 1 / ((n : ℝ) * fmin) < δ_w)
    (p₂ : APParam) (hp2 : p₂.β ≤ ε₀) {r : ℝ} (hr1 : ε₁ ≤ r) (hr2 : r ≤ ε₂) :
    ∃ w ∈ Ioo r (r + δ_w), w < 1 ∧ apCutoffPhi M p₂ r n w = 0 := by
  have hr0 : 0 < r := lt_of_lt_of_le (hε₀.trans h01) hr1
  have hr_lt1 : r < 1 := by linarith
  have hw_lt1 : r + δ_w < 1 := by linarith
  have hFc : ContinuousOn M.F (Icc 0 1) := by simpa [ha] using M.F_continuousOn
  have hAc : ContinuousOn (br_Ah M) (Icc 0 1) := by
    unfold br_Ah; exact (continuousOn_const.add hFc).div_const 2
  -- Continuity of `apCutoffPhi M p₂ r n` on `[r, r + δ_w]`
  have hcont_phi : ContinuousOn (apCutoffPhi M p₂ r n) (Icc r (r + δ_w)) := by
    have hcont_P : ContinuousOn (apPoolP M p₂ n) (Icc r (r + δ_w)) := by
      unfold apPoolP
      have h1 : ContinuousOn (fun w => (p₂.β - p₂.r) *
          poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β)) (Icc r (r + δ_w)) := by
        have hp : ContinuousOn (fun p : ℝ × ℝ => poolAvg n p.1 p.2) Set.univ :=
          (poolAvg_continuous n (by omega)).continuousOn
        have harg : ContinuousOn (fun w => ((1 - M.F w) / 2 + M.F p₂.r, (1 - M.F w) / 2 + M.F p₂.β))
            (Icc r (r + δ_w)) :=
          (((continuousOn_const.sub (hFc.mono (Icc_subset_Icc hr0.le hw_lt1.le))).div_const 2).add continuousOn_const).prodMk
            (((continuousOn_const.sub (hFc.mono (Icc_subset_Icc hr0.le hw_lt1.le))).div_const 2).add continuousOn_const)
        exact continuousOn_const.mul (hp.comp harg (fun _ _ => mem_univ _))
      have h2 : ContinuousOn (fun w => ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1))
          (Icc r (r + δ_w)) := by
        have hbin_eq : EqOn (fun w => ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1))
            (fun w => ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) *
              ∫ v in p₂.β..w, M.F v ^ (n - 1 - k)) (Icc r (r + δ_w)) := by
          intro w hw
          have hβw : p₂.β ≤ w := (hp2.trans (h01.le.trans hr1)).trans hw.1
          have hbin : ∀ v, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) =
              ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F v ^ (n - 1 - k) := by
            intro v; rw [add_pow, show n - 1 + 1 = n by omega]
            refine Finset.sum_congr rfl fun k _ => ?_; ring
          simp_rw [hbin]
          rw [intervalIntegral_finset_sum_local (Finset.range n)
            (f := fun k v => (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F v ^ (n - 1 - k))
            (fun k _ => (((hFc.pow (n - 1 - k)).mono
              (by rw [uIcc_of_le hβw]; exact Icc_subset_Icc p₂.hβ0 (hw.2.trans hw_lt1.le))).intervalIntegrable).const_mul _)]
          refine Finset.sum_congr rfl fun k _ => ?_; rw [intervalIntegral.integral_const_mul]
        refine (continuousOn_finset_sum_local (Finset.range n) fun k _ => ?_).congr hbin_eq
        have hq_c : ContinuousOn (fun w => ((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) (Icc r (r + δ_w)) :=
          continuousOn_const.mul (((continuousOn_const.sub (hFc.mono (Icc_subset_Icc hr0.le hw_lt1.le))).div_const 2).pow k)
        have hi_c : ContinuousOn (fun w => ∫ v in p₂.β..w, M.F v ^ (n - 1 - k)) (Icc r (r + δ_w)) :=
          (continuousOn_primitive_Icc p₂.hβ1 ((hFc.pow (n - 1 - k)).mono (Icc_subset_Icc p₂.hβ0 le_rfl))).mono
            (Icc_subset_Icc (hp2.trans (h01.le.trans hr1)) hw_lt1.le)
        exact hq_c.mul hi_c
      exact h1.add h2
    exact hcont_P.sub ((continuousOn_id.sub continuousOn_const).mul
      ((hAc.mono (Icc_subset_Icc hr0.le hw_lt1.le)).pow (n - 1)))
  -- Strictly positive at `w = r`
  have hphi_r : 0 < apCutoffPhi M p₂ r n r := by
    unfold apCutoffPhi apPoolP
    simp only [sub_self, zero_mul, sub_zero]
    have hFr_lt1 : M.F r < 1 := by
      rw [← M.hF_1]; exact M.F_strictMonoOn (by simpa [ha] using (⟨hr0.le, hr_lt1.le⟩ : r ∈ Icc (0 : ℝ) 1))
        (right_mem_Icc.mpr M.ha1.le) hr_lt1
    have hpool_nn : 0 ≤ (p₂.β - p₂.r) *
        poolAvg n ((1 - M.F r) / 2 + M.F p₂.r) ((1 - M.F r) / 2 + M.F p₂.β) := by
      apply mul_nonneg (sub_nonneg.mpr p₂.hrβ)
      apply poolAvg_nonneg hn
      · linarith [(M.F_mem_Icc_Iic p₂.hr1).1]
      · linarith [(M.F_mem_Icc_Iic p₂.hβ1).1]
    have hβ_lt_r : p₂.β < r := lt_of_le_of_lt hp2 (lt_of_lt_of_le h01 hr1)
    have hint_pos : 0 < ∫ v in p₂.β..r, ((1 - M.F r) / 2 + M.F v) ^ (n - 1) := by
      have hcont_int : ContinuousOn (fun v => ((1 - M.F r) / 2 + M.F v) ^ (n - 1)) (Icc p₂.β r) :=
        (continuousOn_const.add (hFc.mono (Icc_subset_Icc p₂.hβ0 hr_lt1.le))).pow (n - 1)
      apply intervalIntegral.integral_pos hβ_lt_r hcont_int
        (fun v hv => pow_nonneg (by linarith [hFr_lt1, (M.F_mem_Icc_Iic (hv.2.trans hr_lt1.le)).1]) _)
      refine ⟨(p₂.β + r) / 2, ⟨by linarith, by linarith⟩,
        pow_pos (by linarith [hFr_lt1, (M.F_mem_Icc_Iic (by linarith : (p₂.β + r) / 2 ≤ 1)).1]) _⟩
    linarith
  -- Strictly negative at `w = r + δ_w`
  have hphi_hi : apCutoffPhi M p₂ r n (r + δ_w) < 0 := by
    set w := r + δ_w
    have hw0 : 0 ≤ w := by linarith
    have hε0_le1 : ε₀ ≤ 1 := by linarith
    have hε1_le1 : ε₁ ≤ 1 := by linarith
    have hAw_pos : 0 < br_Ah M w := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hw_lt1.le).1]
    have hAw_le1 : br_Ah M w ≤ 1 := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hw_lt1.le).2]
    have hFw_le1 : M.F w ≤ 1 := (M.F_mem_Icc_Iic hw_lt1.le).2
    have hFgap : fmin * (ε₁ - ε₀) ≤ M.F w - M.F p₂.β := by
      have hFβ_le : M.F p₂.β ≤ M.F ε₀ := M.F_monotoneOn_Iic p₂.hβ1 hε0_le1 hp2
      have hF1_le : M.F ε₁ ≤ M.F w := M.F_monotoneOn_Iic hε1_le1 hw_lt1.le (by linarith)
      have hsub : M.F ε₁ - M.F ε₀ = ∫ u in ε₀..ε₁, M.f u :=
        M.F_sub_eq_integral (by linarith [ha]) h01.le hε1_le1
      have hlo : fmin * (ε₁ - ε₀) ≤ ∫ u in ε₀..ε₁, M.f u := by
        have hc : ∫ _ in ε₀..ε₁, fmin = fmin * (ε₁ - ε₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hc]
        exact intervalIntegral.integral_mono_on h01.le intervalIntegrable_const
          ((M.hf_cont.mono (by rw [uIcc_of_le h01.le]; exact Icc_subset_Icc (by linarith [ha]) hε1_le1)).intervalIntegrable)
          (fun u hu => hf_lo u ⟨hε₀.le.trans hu.1, hu.2.trans hε1_le1⟩)
      linarith
    have hrat_nn : 0 ≤ ((1 - M.F w) / 2 + M.F p₂.β) / br_Ah M w :=
      div_nonneg (by linarith [(M.F_mem_Icc_Iic p₂.hβ1).1]) hAw_pos.le
    have hrat_le : ((1 - M.F w) / 2 + M.F p₂.β) / br_Ah M w ≤ 1 - fmin * (ε₁ - ε₀) := by
      rw [div_le_iff₀ hAw_pos]
      have h1 : br_Ah M w - ((1 - M.F w) / 2 + M.F p₂.β) = M.F w - M.F p₂.β := by unfold br_Ah; ring
      have h2 : fmin * (ε₁ - ε₀) * br_Ah M w ≤ fmin * (ε₁ - ε₀) :=
        mul_le_of_le_one_right (mul_pos hfmin (sub_pos.mpr h01)).le hAw_le1
      linarith only [h1, hFgap, h2]
    have hT1 : (p₂.β - p₂.r) * poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) ≤
        br_Ah M w ^ (n - 1) * (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) := by
      have hFr_le_Fβ : M.F p₂.r ≤ M.F p₂.β := M.F_monotoneOn_Iic p₂.hr1 p₂.hβ1 p₂.hrβ
      have hpool_le : poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) ≤
          ((1 - M.F w) / 2 + M.F p₂.β) ^ (n - 1) :=
        (vs_poolAvg_bounds hn (by linarith [(M.F_mem_Icc_Iic p₂.hr1).1]) (by linarith)).2
      have hβr_le1 : p₂.β - p₂.r ≤ 1 := by linarith [p₂.hr0, p₂.hβ1]
      have hpow_le : ((1 - M.F w) / 2 + M.F p₂.β) ^ (n - 1) ≤
          br_Ah M w ^ (n - 1) * (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) := by
        rw [← mul_pow]
        have hmul : (1 - M.F w) / 2 + M.F p₂.β ≤ br_Ah M w * (1 - fmin * (ε₁ - ε₀)) :=
          (div_le_iff₀ hAw_pos).mp hrat_le |>.trans_eq (mul_comm _ _)
        exact pow_le_pow_left₀ (by linarith [(M.F_mem_Icc_Iic p₂.hβ1).1]) hmul (n - 1)
      have hpool_nn : 0 ≤ poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) :=
        poolAvg_nonneg hn (by linarith [(M.F_mem_Icc_Iic p₂.hr1).1]) (by linarith [(M.F_mem_Icc_Iic p₂.hβ1).1])
      calc (p₂.β - p₂.r) * poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β)
          ≤ 1 * poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) :=
            mul_le_mul_of_nonneg_right hβr_le1 hpool_nn
        _ = poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) := one_mul _
        _ ≤ ((1 - M.F w) / 2 + M.F p₂.β) ^ (n - 1) := hpool_le
        _ ≤ br_Ah M w ^ (n - 1) * (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) := hpow_le
    have hT2 : ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) ≤
        br_Ah M w ^ (n - 1) * (1 / ((n : ℝ) * fmin)) := by
      have hβw : p₂.β ≤ w := by linarith
      have hFTC : (n : ℝ) * ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) * M.f v =
          br_Ah M w ^ n - ((1 - M.F w) / 2 + M.F p₂.β) ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        have hcontF : ContinuousOn (fun v => ((1 - M.F w) / 2 + M.F v) ^ n) (Icc p₂.β w) :=
          (continuousOn_const.add (hFc.mono (Icc_subset_Icc p₂.hβ0 hw_lt1.le))).pow n
        have hcontD : ContinuousOn (fun v => (n : ℝ) * (((1 - M.F w) / 2 + M.F v) ^ (n - 1) * M.f v)) (Icc p₂.β w) :=
          continuousOn_const.mul
            (((continuousOn_const.add (hFc.mono (Icc_subset_Icc p₂.hβ0 hw_lt1.le))).pow (n - 1)).mul
              (M.hf_cont.mono (by simpa [ha] using Icc_subset_Icc p₂.hβ0 hw_lt1.le)))
        have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hβw hcontF
          (fun v hv => by
            have hv_oo : v ∈ Ioo M.a 1 := by simpa [ha] using (⟨p₂.hβ0.trans_lt hv.1, hv.2.trans hw_lt1⟩ : v ∈ Ioo (0 : ℝ) 1)
            have hd := ((M.hF_deriv_open v hv_oo).const_add ((1 - M.F w) / 2)).fun_pow n
            exact hd.congr_deriv (by ring))
          ((hcontD.mono (by rw [uIcc_of_le hβw])).intervalIntegrable)
        have hAw_eq : (1 - M.F w) / 2 + M.F w = br_Ah M w := by unfold br_Ah; ring
        rw [hAw_eq] at hEq
        exact hEq
      have hmono_f : fmin * ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) ≤
          ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) * M.f v := by
        rw [← intervalIntegral.integral_const_mul]
        have hcontL : ContinuousOn (fun v => ((1 - M.F w) / 2 + M.F v) ^ (n - 1)) (Icc p₂.β w) :=
          (continuousOn_const.add (hFc.mono (Icc_subset_Icc p₂.hβ0 hw_lt1.le))).pow (n - 1)
        have hcontR : ContinuousOn (fun v => ((1 - M.F w) / 2 + M.F v) ^ (n - 1) * M.f v) (Icc p₂.β w) :=
          hcontL.mul (M.hf_cont.mono (by simpa [ha] using Icc_subset_Icc p₂.hβ0 hw_lt1.le))
        apply intervalIntegral.integral_mono_on hβw
          (((hcontL.mono (by rw [uIcc_of_le hβw])).intervalIntegrable).const_mul fmin)
          ((hcontR.mono (by rw [uIcc_of_le hβw])).intervalIntegrable)
        intro v hv
        have hnn : 0 ≤ ((1 - M.F w) / 2 + M.F v) ^ (n - 1) :=
          pow_nonneg (by linarith [hFw_le1, (M.F_mem_Icc_Iic (hv.2.trans hw_lt1.le)).1]) _
        have hfv : fmin ≤ M.f v := hf_lo v ⟨p₂.hβ0.trans hv.1, hv.2.trans hw_lt1.le⟩
        nlinarith
      have hmul_n := mul_le_mul_of_nonneg_left hmono_f (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have hpow_nn : 0 ≤ ((1 - M.F w) / 2 + M.F p₂.β) ^ n :=
        pow_nonneg (by linarith [(M.F_mem_Icc_Iic p₂.hβ1).1]) n
      have hApow : br_Ah M w ^ n = br_Ah M w ^ (n - 1) * br_Ah M w := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hle_An : ((n : ℝ) * fmin) * ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) ≤
          br_Ah M w ^ (n - 1) := by
        have h1 : br_Ah M w ^ n ≤ br_Ah M w ^ (n - 1) := by
          rw [hApow]; exact mul_le_of_le_one_right (pow_nonneg hAw_pos.le _) hAw_le1
        linarith only [hmul_n, hFTC, hpow_nn, h1,
          show (n : ℝ) * (fmin * ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1)) =
            ((n : ℝ) * fmin) * ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) by ring]
      have hpos_nf : (0 : ℝ) < (n : ℝ) * fmin := by positivity
      rw [mul_one_div, le_div_iff₀ hpos_nf]; linarith only [hle_An, mul_comm ((n : ℝ) * fmin) (∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1))]
    unfold apCutoffPhi apPoolP
    have hmul := mul_lt_mul_of_pos_left hsmall (pow_pos hAw_pos (n - 1))
    have hwr : w - r = δ_w := by dsimp [w]; ring
    rw [hwr]; linarith only [hT1, hT2, hmul]
  obtain ⟨w, hw_cc, hw_phi⟩ := intermediate_value_Icc' (by linarith : r ≤ r + δ_w) hcont_phi
    ⟨hphi_hi.le, hphi_r.le⟩
  have hw_oo : w ∈ Ioo r (r + δ_w) := by
    refine ⟨lt_of_le_of_ne hw_cc.1 ?_, lt_of_le_of_ne hw_cc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  exact ⟨w, hw_oo, lt_trans hw_oo.2 hw_lt1, hw_phi⟩

/-- Pointwise lower bound on the derivative bracket of `apSpaRevOfW M p₂ n - c * br_Ah M ^ n`. -/
private lemma apSpaRevOfW_deriv_bracket_nonneg (M : Market) (ha : M.a = 0) {n : ℕ} (hn2 : 2 ≤ n)
    (p₂ : APParam) {c fmin η w : ℝ} (hc : 0 < c) (hfmin : 0 < fmin) (hη : 0 < η)
    (hf_lo : ∀ v ∈ Icc (0 : ℝ) 1, fmin ≤ M.f v)
    (hFc : ContinuousOn M.F (Icc 0 1)) (hfc : ContinuousOn M.f (Icc 0 1))
    (hw_cc : w ∈ Icc (0 : ℝ) 1) (hw_lt1 : w < 1) (hwη_ge_β : p₂.β ≤ w - η)
    (hf_shift_w : ∀ v ∈ Icc (w - η) w, M.f v ≤ M.f w + c * fmin ^ 2)
    (hpsi_w : 2 * c ≤ (1 - M.F w) / 2 / M.f w - w)
    (hfη_le1 : fmin * η ≤ 1) (htail : (1 - fmin * η) ^ (n - 1) ≤ c * fmin) :
    0 ≤ ((1 - M.F w) / 2) * apPoolQ M p₂ n w - (w * br_Ah M w ^ (n - 1) - apPoolP M p₂ n w) -
      c * br_Ah M w ^ (n - 1) := by
  set δ_f := c * fmin ^ 2
  have hδf : 0 < δ_f := by positivity
  have hAw_pos : 0 < br_Ah M w := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hw_cc.2).1]
  have hAw_le1 : br_Ah M w ≤ 1 := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hw_cc.2).2]
  have hfw : 0 < M.f w := M.hf_pos w (by simpa [ha] using hw_cc)
  have hfw_ge : fmin ≤ M.f w := hf_lo w hw_cc
  have hwη_nn : 0 ≤ w - η := p₂.hβ0.trans hwη_ge_β
  have hwη_le : w - η ≤ w := by linarith
  -- Nonnegativity of `apPoolP M p₂ n w`
  have hP_nn : 0 ≤ apPoolP M p₂ n w := by
    unfold apPoolP
    have h1 : 0 ≤ (p₂.β - p₂.r) * poolAvg n ((1 - M.F w) / 2 + M.F p₂.r) ((1 - M.F w) / 2 + M.F p₂.β) :=
      mul_nonneg (sub_nonneg.mpr p₂.hrβ)
        (poolAvg_nonneg hn2 (by linarith [(M.F_mem_Icc_Iic p₂.hr1).1, (M.F_mem_Icc_Iic hw_cc.2).2])
          (by linarith [(M.F_mem_Icc_Iic p₂.hβ1).1, (M.F_mem_Icc_Iic hw_cc.2).2]))
    have h2 : 0 ≤ ∫ v in p₂.β..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) :=
      intervalIntegral.integral_nonneg (hwη_ge_β.trans hwη_le) fun v hv =>
        pow_nonneg (by linarith [(M.F_mem_Icc_Iic (hv.2.trans hw_cc.2)).1, (M.F_mem_Icc_Iic hw_cc.2).2]) _
    linarith
  -- Lower bound on `apPoolQ M p₂ n w` using `[w - η, w] ⊆ [p₂.β, w]`
  have hQ_ge : br_Ah M w ^ (n - 1) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) ≤ apPoolQ M p₂ n w := by
    have hpool_term_nn : 0 ≤ (p₂.β - p₂.r) * ∑ j ∈ Finset.range (n - 1),
        ((1 - M.F w) / 2 + M.F p₂.r) ^ j * ((1 - M.F w) / 2 + M.F p₂.β) ^ (n - 2 - j) := by
      apply mul_nonneg (sub_nonneg.mpr p₂.hrβ)
      apply Finset.sum_nonneg; intro j _
      exact mul_nonneg
        (pow_nonneg (by linarith [(M.F_mem_Icc_Iic p₂.hr1).1, (M.F_mem_Icc_Iic hw_cc.2).2]) _)
        (pow_nonneg (by linarith [(M.F_mem_Icc_Iic p₂.hβ1).1, (M.F_mem_Icc_Iic hw_cc.2).2]) _)
    have hFL_c : ContinuousOn (fun v => ((1 - M.F w) / 2 + M.F v) ^ (n - 2)) (Icc 0 1) :=
      (continuousOn_const.add hFc).pow (n - 2)
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hFL_c.mono (by rw [uIcc_of_le hwη_ge_β]; exact Icc_subset_Icc p₂.hβ0 (by linarith [hw_cc.2]))).intervalIntegrable)
      ((hFL_c.mono (by rw [uIcc_of_le hwη_le]; exact Icc_subset_Icc hwη_nn hw_cc.2)).intervalIntegrable)
    have hlo_nn : 0 ≤ ∫ v in p₂.β..(w - η), ((1 - M.F w) / 2 + M.F v) ^ (n - 2) :=
      intervalIntegral.integral_nonneg hwη_ge_β fun v hv =>
        pow_nonneg (by linarith [(M.F_mem_Icc_Iic (hv.2.trans (by linarith [hw_cc.2]))).1,
          (M.F_mem_Icc_Iic hw_cc.2).2]) _
    have hFTC : ((n : ℝ) - 1) * ∫ v in (w - η)..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) * M.f v =
        br_Ah M w ^ (n - 1) - ((1 - M.F w) / 2 + M.F (w - η)) ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn2c : n - 1 - 1 = n - 2 := by omega
      have hcontF : ContinuousOn (fun v => ((1 - M.F w) / 2 + M.F v) ^ (n - 1)) (Icc (w - η) w) :=
        (continuousOn_const.add (hFc.mono (Icc_subset_Icc hwη_nn hw_cc.2))).pow (n - 1)
      have hcontD : ContinuousOn (fun v => ((n : ℝ) - 1) * (((1 - M.F w) / 2 + M.F v) ^ (n - 2) * M.f v))
          (Icc (w - η) w) :=
        continuousOn_const.mul ((hFL_c.mono (Icc_subset_Icc hwη_nn hw_cc.2)).mul
          (hfc.mono (Icc_subset_Icc hwη_nn hw_cc.2)))
      have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hwη_le hcontF
        (fun v hv => by
          have hv_oo : v ∈ Ioo M.a 1 := by
            simpa [ha] using (⟨hwη_nn.trans_lt hv.1, hv.2.trans hw_lt1⟩ : v ∈ Ioo (0 : ℝ) 1)
          have hd := ((M.hF_deriv_open v hv_oo).const_add ((1 - M.F w) / 2)).fun_pow (n - 1)
          rw [hn1c, hn2c] at hd; exact hd.congr_deriv (by ring))
        ((hcontD.mono (by rw [uIcc_of_le hwη_le])).intervalIntegrable)
      have hAw_eq : (1 - M.F w) / 2 + M.F w = br_Ah M w := by unfold br_Ah; ring
      rw [hAw_eq] at hEq; exact hEq
    have hf_ub : ∫ v in (w - η)..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) * M.f v ≤
        (M.f w + δ_f) * ∫ v in (w - η)..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcontL : ContinuousOn (fun v => ((1 - M.F w) / 2 + M.F v) ^ (n - 2) * M.f v) (Icc (w - η) w) :=
        (hFL_c.mono (Icc_subset_Icc hwη_nn hw_cc.2)).mul (hfc.mono (Icc_subset_Icc hwη_nn hw_cc.2))
      have hcontR : ContinuousOn (fun v => ((1 - M.F w) / 2 + M.F v) ^ (n - 2)) (Icc (w - η) w) :=
        hFL_c.mono (Icc_subset_Icc hwη_nn hw_cc.2)
      apply intervalIntegral.integral_mono_on hwη_le
        ((hcontL.mono (by rw [uIcc_of_le hwη_le])).intervalIntegrable)
        (((hcontR.mono (by rw [uIcc_of_le hwη_le])).intervalIntegrable).const_mul (M.f w + δ_f))
      intro v hv
      have hnn : 0 ≤ ((1 - M.F w) / 2 + M.F v) ^ (n - 2) :=
        pow_nonneg (by linarith [(M.F_mem_Icc_Iic (hv.2.trans hw_cc.2)).1, (M.F_mem_Icc_Iic hw_cc.2).2]) _
      have hfv := hf_shift_w v hv
      nlinarith
    have hFgap_η : fmin * η ≤ M.F w - M.F (w - η) := by
      rw [M.F_sub_eq_integral (by linarith [ha]) hwη_le hw_cc.2]
      have hc' : ∫ _ in (w - η)..w, fmin = fmin * η := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc']
      exact intervalIntegral.integral_mono_on hwη_le intervalIntegrable_const
        ((hfc.mono (by rw [uIcc_of_le hwη_le]; exact Icc_subset_Icc hwη_nn hw_cc.2)).intervalIntegrable)
        (fun v hv => hf_lo v ⟨hwη_nn.trans hv.1, hv.2.trans hw_cc.2⟩)
    have hFL_le : (1 - M.F w) / 2 + M.F (w - η) ≤ br_Ah M w * (1 - fmin * η) := by
      have h1 : br_Ah M w - ((1 - M.F w) / 2 + M.F (w - η)) = M.F w - M.F (w - η) := by unfold br_Ah; ring
      have h2 : fmin * η * br_Ah M w ≤ fmin * η := mul_le_of_le_one_right (mul_pos hfmin hη).le hAw_le1
      linarith only [h1, hFgap_η, h2]
    have hpow_le : ((1 - M.F w) / 2 + M.F (w - η)) ^ (n - 1) ≤
        br_Ah M w ^ (n - 1) * (1 - fmin * η) ^ (n - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [(M.F_mem_Icc_Iic (by linarith [hw_cc.2] : w - η ≤ 1)).1,
        (M.F_mem_Icc_Iic hw_cc.2).2]) hFL_le (n - 1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hstep_int : br_Ah M w ^ (n - 1) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) ≤
        ((n : ℝ) - 1) * ∫ v in (w - η)..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) := by
      have hden : 0 < M.f w + δ_f := by positivity
      have hmul := mul_le_mul_of_nonneg_left hf_ub hn1_pos.le
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      linarith only [hFTC, hmul, hpow_le,
        show ((n : ℝ) - 1) * ((M.f w + δ_f) * ∫ v in (w - η)..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2)) =
          (((n : ℝ) - 1) * ∫ v in (w - η)..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2)) * (M.f w + δ_f) by ring]
    unfold apPoolQ
    rw [← hsp, mul_add]
    nlinarith only [hpool_term_nn, hlo_nn, hn1_pos, hstep_int]
  have hqw_nn : 0 ≤ (1 - M.F w) / 2 := by linarith [(M.F_mem_Icc_Iic hw_cc.2).2]
  have hqw_le : (1 - M.F w) / 2 ≤ 1 / 2 := by linarith [(M.F_mem_Icc_Iic hw_cc.2).1]
  have hshift_err : ((1 - M.F w) / 2) / M.f w - ((1 - M.F w) / 2) / (M.f w + δ_f) ≤ c / 2 := by
    rw [div_sub_div _ _ hfw.ne' (by positivity), div_le_iff₀ (mul_pos hfw (by positivity))]
    have hnum : (1 - M.F w) / 2 * (M.f w + δ_f) - M.f w * ((1 - M.F w) / 2) = (1 - M.F w) / 2 * δ_f := by ring
    rw [hnum]
    have h1 : (1 - M.F w) / 2 * δ_f ≤ (1 / 2) * (c * fmin ^ 2) := mul_le_mul_of_nonneg_right hqw_le hδf.le
    have h2 : fmin ^ 2 ≤ M.f w * (M.f w + δ_f) := by nlinarith only [hfw_ge, hfmin, hδf]
    nlinarith only [h1, h2, hc]
  have htail_err : ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - fmin * η) ^ (n - 1) ≤ c / 2 := by
    have h1 : ((1 - M.F w) / 2) / (M.f w + δ_f) ≤ 1 / (2 * fmin) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqw_le, hfw_ge, hδf, hqw_nn, hfmin]
    have h2 := mul_le_mul h1 htail (pow_nonneg (by linarith) _) (by positivity)
    have h3 : 1 / (2 * fmin) * (c * fmin) = c / 2 := by field_simp [hfmin.ne']
    linarith only [h2, h3]
  have hstep : c ≤ ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) - w := by
    have hid : ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) - w =
        (((1 - M.F w) / 2) / M.f w - w) - (((1 - M.F w) / 2) / M.f w - ((1 - M.F w) / 2) / (M.f w + δ_f)) -
        ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - fmin * η) ^ (n - 1) := by ring
    linarith only [hid, hpsi_w, hshift_err, htail_err]
  have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hAw_pos.le (n - 1))
  have hQ_mul := mul_le_mul_of_nonneg_left hQ_ge hqw_nn
  have hrew : br_Ah M w ^ (n - 1) * (((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) - w) =
      ((1 - M.F w) / 2) * (br_Ah M w ^ (n - 1) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1))) -
        w * br_Ah M w ^ (n - 1) := by ring
  linarith only [hmul, hQ_mul, hP_nn, hrew]

/-- **Step B1 (Uniform Gain of `SPA(ε₂)` over `SPA(ε₁)` against any `p₂` with `p₂.β ≤ ε₀`)**:
For `0 < ε₀ < ε₂ < v2Inf M`, setting `ε₁ = (ε₀ + ε₂)/2`, there exist `c > 0` and `N₁ ≥ 2` such
that for all `n ≥ N₁` and every `p₂` with `p₂.β ≤ ε₀`, there is an interior cutoff
`w₁ ∈ (ε₁, (ε₁ + ε₂)/2)` for `(SPA(ε₁), p₂)` and
`c * (br_Ah M ε₂ ^ n - br_Ah M ((ε₁ + ε₂)/2) ^ n) ≤ apRev (M.br_atN n) hm (SPA ε₂) p₂ - apRev (M.br_atN n) hm (SPA ε₁) p₂`. -/
private lemma apRev_spa_step_gain (M : Market) (hm : M.m = 2) (ha : M.a = 0)
    {ε₀ ε₂ : ℝ} (hε₀ : 0 < ε₀) (h02 : ε₀ < ε₂) (h2inf : ε₂ < v2Inf M)
    (h10 : 0 ≤ (ε₀ + ε₂) / 2 := by linarith)
    (h11 : (ε₀ + ε₂) / 2 ≤ 1 := by linarith [(v2Inf_mem_Ioo M hm ha).2])
    (h20 : 0 ≤ ε₂ := by linarith)
    (h21 : ε₂ ≤ 1 := by linarith [(v2Inf_mem_Ioo M hm ha).2]) :
    let ε₁ := (ε₀ + ε₂) / 2
    ∃ c > 0, ∃ N₁ ≥ 2, ∀ n ≥ N₁, ∀ p₂ : APParam, p₂.β ≤ ε₀ →
      (∃ w₁ ∈ Ioo ε₁ ((ε₁ + ε₂) / 2), w₁ < 1 ∧ apCutoffPhi M p₂ ε₁ n w₁ = 0) ∧
      c * (br_Ah M ε₂ ^ n - br_Ah M ((ε₁ + ε₂) / 2) ^ n) ≤
        apRev (M.br_atN n) hm (APParam.spa ε₂ h20 h21) p₂ -
        apRev (M.br_atN n) hm (APParam.spa ε₁ h10 h11) p₂ := by
  intro ε₁
  have hv2_lt1 : v2Inf M < 1 := (v2Inf_mem_Ioo M hm ha).2
  have h01 : ε₀ < ε₁ := by dsimp [ε₁]; linarith
  have h12 : ε₁ < ε₂ := by dsimp [ε₁]; linarith
  set ε₃ := (ε₂ + v2Inf M) / 2
  have h23 : ε₂ < ε₃ := by dsimp [ε₃]; linarith
  have h3inf : ε₃ < v2Inf M := by dsimp [ε₃]; linarith
  have h3_lt1 : ε₃ < 1 := h3inf.trans hv2_lt1
  obtain ⟨fmin, hfmin, hf_lo0⟩ := M.exists_f_min
  have hf_lo : ∀ v ∈ Icc (0 : ℝ) 1, fmin ≤ M.f v := by simpa [ha] using hf_lo0
  have hFc : ContinuousOn M.F (Icc 0 1) := by simpa [ha] using M.F_continuousOn
  have hfc : ContinuousOn M.f (Icc 0 1) := by simpa [ha] using M.hf_cont
  -- 1. Uniform margin `2 c ≤ (1 - F v)/(2 f v) - v = -psi v` on `[0, ε₃]`
  have hpsi_cont : ContinuousOn M.psi (Icc 0 ε₃) := by
    unfold Market.psi
    exact continuousOn_id.sub
      ((continuousOn_const.sub (hFc.mono (Icc_subset_Icc le_rfl h3_lt1.le))).div
        (continuousOn_const.mul (hfc.mono (Icc_subset_Icc le_rfl h3_lt1.le)))
        fun v hv => mul_ne_zero M.m_pos_real.ne'
          (M.hf_pos v (by simpa [ha] using (⟨hv.1, hv.2.trans h3_lt1.le⟩ : v ∈ Icc (0 : ℝ) 1))).ne')
  obtain ⟨vm, hvm_cc, hvm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr (by linarith)⟩ hpsi_cont
  have hvm_neg : M.psi vm < 0 := psi_neg_of_lt_v2Inf M hm ha hvm_cc.1 (lt_of_le_of_lt hvm_cc.2 h3inf)
  set c := (-M.psi vm) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hpsi_box : ∀ v ∈ Icc (0 : ℝ) ε₃, 2 * c ≤ ((1 - M.F v) / 2) / M.f v - v := by
    intro v hv
    have hle : M.psi v ≤ M.psi vm := hvm_max hv
    have hfv : 0 < M.f v := M.hf_pos v (by simpa [ha] using (⟨hv.1, hv.2.trans h3_lt1.le⟩ : v ∈ Icc (0 : ℝ) 1))
    have hrew : ((1 - M.F v) / 2) / M.f v - v = -M.psi v := by
      unfold Market.psi; rw [hm]; push_cast; field_simp [hfv.ne']; ring
    rw [hrew]; dsimp [c]; linarith
  -- 2. Uniform continuity of `M.f` on `[0, 1]` → pick `η` with `f v ≤ f w + δ_f` on `[w - η, w]`
  set δ_f := c * fmin ^ 2
  have hδf : 0 < δ_f := by positivity
  obtain ⟨η₁, hη₁, hf_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hfc) δ_f hδf
  set η := min ((ε₁ - ε₀) / 2) (η₁ / 2)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hf_shift : ∀ w ∈ Icc ε₁ ε₃, ∀ v ∈ Icc (w - η) w, M.f v ≤ M.f w + δ_f := by
    intro w hw v hv
    have hw_cc : w ∈ Icc (0 : ℝ) 1 := ⟨h10.trans hw.1, hw.2.trans h3_lt1.le⟩
    have hv_cc : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1, hv.1, min_le_left ((ε₁ - ε₀) / 2) (η₁ / 2)],
      hv.2.trans hw_cc.2⟩
    have hd : dist v w < η₁ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.2)]
      linarith [hv.1, min_le_right ((ε₁ - ε₀) / 2) (η₁ / 2)]
    have h := hf_uc v hv_cc w hw_cc hd
    rw [Real.dist_eq, abs_lt] at h; linarith
  -- 3. Cutoff window `δ_w` so `ε₁ + δ_w < (ε₁ + ε₂)/2` and `ε₂ + δ_w < ε₃`
  set δ_w := min ((ε₂ - ε₁) / 4) ((ε₃ - ε₂) / 2)
  have hδw : 0 < δ_w := lt_min (by linarith) (by linarith)
  have h2δ_lt3 : ε₂ + δ_w < ε₃ := by linarith [min_le_right ((ε₂ - ε₁) / 4) ((ε₃ - ε₂) / 2)]
  have h1δ_lt_mid : ε₁ + δ_w < (ε₁ + ε₂) / 2 := by
    linarith [min_le_left ((ε₂ - ε₁) / 4) ((ε₃ - ε₂) / 2)]
  -- 4. Choose `N₁` large enough for cutoff existence and tail decay
  have hfgap_le1 : fmin * (ε₁ - ε₀) ≤ 1 := by
    have hsub := M.F_sub_eq_integral (by linarith [ha] : M.a ≤ ε₀) h01.le h11
    have hlo : fmin * (ε₁ - ε₀) ≤ ∫ u in ε₀..ε₁, M.f u := by
      have hc' : ∫ _ in ε₀..ε₁, fmin = fmin * (ε₁ - ε₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc']
      exact intervalIntegral.integral_mono_on h01.le intervalIntegrable_const
        ((hfc.mono (by rw [uIcc_of_le h01.le]; exact Icc_subset_Icc hε₀.le h11)).intervalIntegrable)
        (fun u hu => hf_lo u ⟨hε₀.le.trans hu.1, hu.2.trans h11⟩)
    linarith [(M.F_mem_Icc_Iic h11).2, (M.F_mem_Icc_Iic (by linarith : ε₀ ≤ 1)).1]
  have hfη_le1 : fmin * η ≤ 1 := by
    have hle : η ≤ ε₁ - ε₀ := (min_le_left _ _).trans (by linarith)
    nlinarith
  have hfgap_pos : 0 < fmin * (ε₁ - ε₀) := mul_pos hfmin (sub_pos.mpr h01)
  have hfη_pos : 0 < fmin * η := mul_pos hfmin hη
  have hlim_cut : Tendsto (fun n : ℕ =>
      (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) + 1 / ((n : ℝ) * fmin)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - fmin * (ε₁ - ε₀))
      (by linarith) (by linarith)).comp (tendsto_sub_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hfmin)
    simpa using h1.add h2
  have hlim_tail : Tendsto (fun n : ℕ => (1 - fmin * η) ^ (n - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp (tendsto_sub_atTop_nat 1)
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) + 1 / ((n : ℝ) * fmin) < δ_w ∧
      (1 - fmin * η) ^ (n - 1) ≤ c * fmin := by
    filter_upwards [eventually_ge_atTop 2,
      hlim_cut.eventually (Iio_mem_nhds hδw),
      hlim_tail.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c * fmin))] with n h2 hcut htail
    exact ⟨h2, hcut, htail⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c, hc, max N₁ 2, le_max_right _ _, fun n hn p₂ hp2 => ?_⟩
  obtain ⟨hn2, hcut, htail⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  -- Obtain cutoffs `w₁ ∈ (ε₁, ε₁ + δ_w)` and `w₂ ∈ (ε₂, ε₂ + δ_w)`
  obtain ⟨w₁, hw1_oo, hw1_lt1, hphi1⟩ := apCutoff_exists_uniform M ha hε₀ h01 h12 hδw
    (h2δ_lt3.trans h3_lt1) hfmin hf_lo hn2 hcut p₂ hp2 le_rfl h12.le
  obtain ⟨w₂, hw2_oo, hw2_lt1, hphi2⟩ := apCutoff_exists_uniform M ha hε₀ h01 h12 hδw
    (h2δ_lt3.trans h3_lt1) hfmin hf_lo hn2 hcut p₂ hp2 h12.le le_rfl
  refine ⟨⟨w₁, ⟨hw1_oo.1, hw1_oo.2.trans h1δ_lt_mid⟩, hw1_lt1, hphi1⟩, ?_⟩
  have hrev1 := (spa_ap_isSR_of_cutoff M hm ha hn2 p₂ h10 (h12.trans (h23.trans h3_lt1))
    (lt_of_le_of_lt hp2 h01) hw1_oo.1 hw1_lt1 hphi1).2
  have hrev2 := (spa_ap_isSR_of_cutoff M hm ha hn2 p₂ h20 (h23.trans h3_lt1)
    (lt_of_le_of_lt hp2 h02) hw2_oo.1 hw2_lt1 hphi2).2
  rw [hrev1, hrev2]
  have hw12 : w₁ ≤ w₂ := by linarith [hw1_oo.2, h1δ_lt_mid, hw2_oo.1]
  -- Monotonicity of `w ↦ apSpaRevOfW M p₂ n w - c * br_Ah M w ^ n` on `[w₁, w₂]`
  let G : ℝ → ℝ := fun t => apSpaRevOfW M p₂ n t - c * br_Ah M t ^ n
  have hGd : ∀ w ∈ Icc w₁ w₂,
      HasDerivAt G ((n : ℝ) * (M.f w / 2) *
        (((1 - M.F w) / 2) * apPoolQ M p₂ n w - (w * br_Ah M w ^ (n - 1) - apPoolP M p₂ n w) -
          c * br_Ah M w ^ (n - 1))) w := by
    intro w hw
    have hw_oo : w ∈ Ioo M.a 1 := by
      simpa [ha] using (⟨lt_trans (hε₀.trans h01) (lt_of_lt_of_le hw1_oo.1 hw.1),
        lt_of_le_of_lt hw.2 hw2_lt1⟩ : w ∈ Ioo (0 : ℝ) 1)
    have hβw : p₂.β < w := lt_of_le_of_lt hp2 (lt_trans h01 (lt_of_lt_of_le hw1_oo.1 hw.1))
    have h1 := apSpaRevOfW_hasDerivAt M ha hn2 p₂ hβw (lt_of_le_of_lt hw.2 hw2_lt1)
    have hA_d : HasDerivAt (br_Ah M) (M.f w / 2) w := by
      unfold br_Ah; simpa using ((M.hF_deriv_open w hw_oo).const_add (1 : ℝ)).div_const 2
    have h2 := (hA_d.fun_pow n).const_mul c
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hderiv_nn : ∀ w ∈ Icc w₁ w₂,
      0 ≤ ((1 - M.F w) / 2) * apPoolQ M p₂ n w - (w * br_Ah M w ^ (n - 1) - apPoolP M p₂ n w) -
        c * br_Ah M w ^ (n - 1) := by
    intro w hw
    have hw_box : w ∈ Icc ε₁ ε₃ := ⟨hw1_oo.1.le.trans hw.1, hw.2.trans (hw2_oo.2.le.trans h2δ_lt3.le)⟩
    have hw_cc : w ∈ Icc (0 : ℝ) 1 := ⟨h10.trans hw_box.1, hw_box.2.trans h3_lt1.le⟩
    exact apSpaRevOfW_deriv_bracket_nonneg M ha hn2 p₂ hc hfmin hη hf_lo hFc hfc hw_cc
      (hw_box.2.trans_lt h3_lt1)
      (by linarith [hp2, hw_box.1, min_le_left ((ε₁ - ε₀) / 2) (η₁ / 2)])
      (hf_shift w hw_box) (hpsi_box w ⟨hw_cc.1, hw_box.2⟩) hfη_le1 htail
  have hmono : MonotoneOn G (Icc w₁ w₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc w₁ w₂)
    · exact fun w hw => (hGd w hw).continuousAt.continuousWithinAt
    · exact fun w hw => (hGd w (interior_subset hw)).differentiableAt.differentiableWithinAt
    · intro w hw
      have hw_cc : w ∈ Icc w₁ w₂ := interior_subset hw
      rw [(hGd w hw_cc).deriv]
      have hfw : 0 < M.f w := M.hf_pos w (by
        simpa [ha] using (⟨h10.trans (hw1_oo.1.le.trans hw_cc.1), hw_cc.2.trans hw2_lt1.le⟩ : w ∈ Icc (0 : ℝ) 1))
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hderiv_nn w hw_cc)
  have hG_le := hmono (left_mem_Icc.mpr hw12) (right_mem_Icc.mpr hw12) hw12
  have hmid1 : (ε₁ + ε₂) / 2 ≤ 1 := by linarith [h12, h23, h3_lt1]
  have hAw1_le : br_Ah M w₁ ≤ br_Ah M ((ε₁ + ε₂) / 2) := by
    unfold br_Ah
    linarith [M.F_monotoneOn_Iic hw1_lt1.le hmid1 (hw1_oo.2.le.trans h1δ_lt_mid.le)]
  have hA2_le : br_Ah M ε₂ ≤ br_Ah M w₂ := by
    unfold br_Ah
    linarith [M.F_monotoneOn_Iic h21 hw2_lt1.le hw2_oo.1.le]
  have hAw1_nn : 0 ≤ br_Ah M w₁ := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hw1_lt1.le).1]
  have hA2_nn : 0 ≤ br_Ah M ε₂ := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic h21).1]
  have hp1 : br_Ah M w₁ ^ n ≤ br_Ah M ((ε₁ + ε₂) / 2) ^ n := pow_le_pow_left₀ hAw1_nn hAw1_le n
  have hp2' : br_Ah M ε₂ ^ n ≤ br_Ah M w₂ ^ n := pow_le_pow_left₀ hA2_nn hA2_le n
  dsimp only [G] at hG_le
  nlinarith only [hG_le, hp1, hp2', hc]

/-! #### Step B2: Top-of-Market Cutoff Bound & Revenue Comparison for `p₁.β, p₂.β ≤ ε₀` -/

/-- If `max p₁.β p₂.β ≤ u < 1` and `apSigma M p₁ p₂ θ u = 0`, then `effDist M θ 0 v = M.A v`
for every `v ∈ [u, 1]`. -/
private lemma duopoly_ap_eq_A_of_sigma_zero (M : Market) (hm : M.m = 2) (p₁ p₂ : APParam)
    {θ : VisitStrategy M} (hSR : IsSR M (duopolyAPProfile M hm p₁ p₂) θ)
    {u : ℝ} (hβu : max p₁.β p₂.β ≤ u) (hu1 : u < 1) (hσ0 : apSigma M p₁ p₂ θ u = 0) :
    ∀ v ∈ Icc u 1, effDist M θ 0 v = M.A v := by
  have hσ_zero : ∀ v ∈ Icc u 1, apSigma M p₁ p₂ θ v = 0 := by
    intro v hv
    apply le_antisymm (duopoly_ap_top_sigma_le_zero M hm p₁ p₂ hSR hβu hu1.le hσ0.le v hv)
    have hSR_sw := isSR_swapVisit M hm p₁ p₂ hSR
    have hβ_sw : max p₂.β p₁.β ≤ u := by rw [max_comm]; exact hβu
    have hσ_sw : apSigma M p₂ p₁ (swapVisit M hm θ) u ≤ 0 := by
      rw [apSigma_swapVisit, hσ0, neg_zero]
    have h := duopoly_ap_top_sigma_le_zero M hm p₂ p₁ hSR_sw hβ_sw hu1.le hσ_sw v hv
    rw [apSigma_swapVisit] at h; linarith
  have hσ_sub : ∀ {x y : ℝ}, u ≤ x → x ≤ y → y ≤ 1 →
      ∫ t in x..y, ((effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) = 0 := by
    intro x y hux hxy hy1
    have hs := apSigma_sub M p₁ p₂ θ (hxy.trans hy1) hy1
    rw [hσ_zero x ⟨hux, hxy.trans hy1⟩, hσ_zero y ⟨hux.trans hxy, hy1⟩, sub_self] at hs
    rw [hs]
    apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le hxy] at ht; dsimp only
    rw [alloc_apMech_ge_β M p₁ _ ((le_max_left _ _).trans (hβu.trans (hux.trans ht.1))),
        alloc_apMech_ge_β M p₂ _ ((le_max_right _ _).trans (hβu.trans (hux.trans ht.1)))]
  intro v hv
  have hA_eq : M.A v = (1 + M.F v) / 2 := by unfold Market.A; rw [hm]; push_cast; ring
  have hsum := duopoly_effDist_sum M hm θ hv.2
  suffices heq : effDist M θ 0 v = effDist M θ (rivalIdx M) v by rw [hA_eq]; linarith
  by_contra hne
  let φ : ℝ → ℝ := fun t => (effDist M θ 0 t) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)
  have hφ_cont : ContinuousOn φ (Icc u 1) :=
    (((effDist_continuousOn θ 0).pow _).sub ((effDist_continuousOn θ (rivalIdx M)).pow _)).mono
      (fun _ ht => ht.2)
  have hφ_ne : φ v ≠ 0 := by
    dsimp only [φ]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (sub_neg.mpr (pow_lt_pow_left₀ hlt (effDist_nonneg θ 0 hv.2) M.n_sub_one_ne_zero)).ne
    · exact (sub_pos.mpr (pow_lt_pow_left₀ hgt (effDist_nonneg θ (rivalIdx M) hv.2) M.n_sub_one_ne_zero)).ne'
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hφ_cont v hv) (|φ v| / 2) (by positivity)
  have hsub_ivl : ∃ a b : ℝ, u ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ t ∈ Icc a b, dist t v < δ := by
    rcases lt_or_eq_of_le hv.2 with hvlt | rfl
    · refine ⟨v, min (v + δ / 2) 1, hv.1, lt_min (by linarith) hvlt, min_le_right _ _, fun t ht => ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2.trans (min_le_left _ _)]
    · refine ⟨max (1 - δ / 2) u, 1, le_max_right _ _, max_lt (by linarith) hu1, le_rfl, fun t ht => ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [le_max_left (1 - δ / 2) u, ht.1]
  obtain ⟨a, b, hua, hab, hb1, hdist⟩ := hsub_ivl
  have hint0 : ∫ t in a..b, φ t = 0 := hσ_sub hua hab.le hb1
  rcases lt_or_gt_of_ne hφ_ne with hneg | hpos
  · have hpos_neg : ∀ t ∈ Icc a b, 0 < -φ t := fun t ht => by
      have hb := hball ⟨hua.trans ht.1, ht.2.trans hb1⟩ (hdist t ht)
      rw [Real.dist_eq, abs_of_neg hneg] at hb
      linarith [(abs_lt.mp hb).2]
    have hint_pos : 0 < ∫ t in a..b, (-φ t) :=
      intervalIntegral.integral_pos hab (hφ_cont.neg.mono (Icc_subset_Icc hua hb1))
        (fun t ht => (hpos_neg t ⟨ht.1.le, ht.2⟩).le)
        ⟨a, left_mem_Icc.mpr hab.le, hpos_neg a (left_mem_Icc.mpr hab.le)⟩
    rw [intervalIntegral.integral_neg, hint0, neg_zero] at hint_pos
    exact lt_irrefl _ hint_pos
  · have hpos_p : ∀ t ∈ Icc a b, 0 < φ t := fun t ht => by
      have hb := hball ⟨hua.trans ht.1, ht.2.trans hb1⟩ (hdist t ht)
      rw [Real.dist_eq, abs_of_pos hpos] at hb
      linarith [(abs_lt.mp hb).1]
    have hint_pos : 0 < ∫ t in a..b, φ t :=
      intervalIntegral.integral_pos hab (hφ_cont.mono (Icc_subset_Icc hua hb1))
        (fun t ht => (hpos_p t ⟨ht.1.le, ht.2⟩).le)
        ⟨a, left_mem_Icc.mpr hab.le, hpos_p a (left_mem_Icc.mpr hab.le)⟩
    linarith

/-- Uniform top-of-market symmetry for small asking prices: for `0 < ε₀ < ε₁ < 1` (at `a = 0`),
for all sufficiently large `n`, EVERY `(p₁, p₂)` with `p₁.β, p₂.β ≤ ε₀` and EVERY `IsSR`
continuation `θ` satisfies `effDist (M.br_atN n) θ 0 v = M.A v` for all `v ∈ [ε₁, 1]`. -/
private lemma duopoly_ap_bottom_top_eq_A (M : Market) (hm : M.m = 2) (ha : M.a = 0)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (h01 : ε₀ < ε₁) (h11 : ε₁ < 1) :
    ∃ N₂ ≥ 2, ∀ n ≥ N₂, ∀ (p₁ p₂ : APParam), p₁.β ≤ ε₀ → p₂.β ≤ ε₀ →
      ∀ θ : VisitStrategy (M.br_atN n),
        IsSR (M.br_atN n) (duopolyAPProfile (M.br_atN n) hm p₁ p₂) θ →
        ∀ v ∈ Icc ε₁ 1, effDist (M.br_atN n) θ 0 v = M.A v := by
  obtain ⟨fmin, hfmin, hf_lo0⟩ := M.exists_f_min
  have hf_lo : ∀ v ∈ Icc (0 : ℝ) 1, fmin ≤ M.f v := by simpa [ha] using hf_lo0
  have hfc : ContinuousOn M.f (Icc 0 1) := by simpa [ha] using M.hf_cont
  have hfgap1 : fmin * (ε₁ - ε₀) ≤ 1 := by
    have hsub := M.F_sub_eq_integral (by linarith [ha] : M.a ≤ ε₀) h01.le h11.le
    have hlo : fmin * (ε₁ - ε₀) ≤ ∫ u in ε₀..ε₁, M.f u := by
      have hc' : ∫ _ in ε₀..ε₁, fmin = fmin * (ε₁ - ε₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc']
      exact intervalIntegral.integral_mono_on h01.le intervalIntegrable_const
        ((hfc.mono (by rw [uIcc_of_le h01.le]; exact Icc_subset_Icc hε₀.le h11.le)).intervalIntegrable)
        (fun u hu => hf_lo u ⟨hε₀.le.trans hu.1, hu.2.trans h11.le⟩)
    linarith [(M.F_mem_Icc_Iic h11.le).2, (M.F_mem_Icc_Iic (by linarith : ε₀ ≤ 1)).1]
  have hfgap_pos : 0 < fmin * (ε₁ - ε₀) := mul_pos hfmin (sub_pos.mpr h01)
  have hlim_L : Tendsto (fun n : ℕ =>
      ((ε₁ - ε₀) / 2) * (1 - (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1))) atTop (𝓝 ((ε₁ - ε₀) / 2)) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - fmin * (ε₁ - ε₀) / 2)
      (by linarith) (by linarith)).comp (tendsto_sub_atTop_nat 1)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul ((ε₁ - ε₀) / 2)
  have hlim_R : Tendsto (fun n : ℕ => (1 - fmin * (ε₁ - ε₀)) ^ (n - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp (tendsto_sub_atTop_nat 1)
  have hdiff_lim : Tendsto (fun n : ℕ =>
      ((ε₁ - ε₀) / 2) * (1 - (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1)) -
        (1 - fmin * (ε₁ - ε₀)) ^ (n - 1)) atTop (𝓝 ((ε₁ - ε₀) / 2)) := by
    simpa using hlim_L.sub hlim_R
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) <
        ((ε₁ - ε₀) / 2) * (1 - (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1)) := by
    filter_upwards [eventually_ge_atTop 2,
      hdiff_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < (ε₁ - ε₀) / 2))] with n h2 hd
    exact ⟨h2, by linarith⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev
  -- Core one-sided contradiction: `apSigma Mn p₁ p₂ θ ε₁ < 0` is impossible for `n ≥ N₂`
  have hnot_neg : ∀ n ≥ N₂, ∀ (p₁ p₂ : APParam), p₁.β ≤ ε₀ → p₂.β ≤ ε₀ →
      ∀ θ : VisitStrategy (M.br_atN n),
        IsSR (M.br_atN n) (duopolyAPProfile (M.br_atN n) hm p₁ p₂) θ →
        ¬ apSigma (M.br_atN n) p₁ p₂ θ ε₁ < 0 := by
    intro n hn p₁ p₂ hp1 hp2
    obtain ⟨hn2, hineq⟩ := hN₂ n hn
    set Mn := M.br_atN n
    have hMn_m : Mn.m = 2 := hm
    have hMn_n : Mn.n = n := M.br_atN_n hn2
    intro θ hSR hσ_neg
    set βbar := max p₁.β p₂.β
    have hβbar_le : βbar ≤ ε₀ := max_le hp1 hp2
    have hβbar_lt : βbar < ε₁ := lt_of_le_of_lt hβbar_le h01
    have hβbar_nn : 0 ≤ βbar := p₁.hβ0.trans (le_max_left _ _)
    -- 1. `apSigma < 0` everywhere on `[βbar, ε₁]`
    have hneg_seg : ∀ t ∈ Icc βbar ε₁, apSigma Mn p₁ p₂ θ t < 0 := by
      intro t ht
      by_contra hge; push Not at hge
      have hex0 : ∃ v₀ ∈ Icc t ε₁, apSigma Mn p₁ p₂ θ v₀ = 0 := by
        have hcont : ContinuousOn (apSigma Mn p₁ p₂ θ) (Icc t ε₁) :=
          (apSigma_continuousOn Mn p₁ p₂ θ).mono (fun _ hx => hx.2.trans h11.le)
        exact intermediate_value_Icc' ht.2 hcont ⟨hσ_neg.le, hge⟩
      obtain ⟨v₀, hv₀, hσv₀⟩ := hex0
      have hle0 := duopoly_ap_top_sigma_le_zero Mn hMn_m p₁ p₂ hSR (ht.1.trans hv₀.1)
        (hv₀.2.trans h11.le) hσv₀.le ε₁ ⟨hv₀.2, h11.le⟩
      have hSR_sw := isSR_swapVisit Mn hMn_m p₁ p₂ hSR
      have hge0 := duopoly_ap_top_sigma_le_zero Mn hMn_m p₂ p₁ hSR_sw
        (by rw [max_comm]; exact ht.1.trans hv₀.1) (hv₀.2.trans h11.le)
        (by rw [apSigma_swapVisit Mn hMn_m, hσv₀, neg_zero]) ε₁ ⟨hv₀.2, h11.le⟩
      rw [apSigma_swapVisit Mn hMn_m] at hge0
      linarith
    -- 2. `G₀` is constant on `[βbar, ε₁]`
    have hG0_const : ∀ t ∈ Icc βbar ε₁, effDist Mn θ 0 t = effDist Mn θ 0 ε₁ := fun t ht =>
      (duopoly_ap_effDist_const_of_sigma_neg Mn hm p₁ p₂ hSR ht.2 h11.le
        (fun s hs => hneg_seg s ⟨ht.1.trans hs.1.le, hs.2.le⟩)).symm
    -- 3. `M.A ε₁ ≤ effDist Mn θ 0 ε₁`
    have hG0_ge_A : M.A ε₁ ≤ effDist Mn θ 0 ε₁ := by
      have hle_top := duopoly_ap_top_sigma_le_zero Mn hm p₁ p₂ hSR hβbar_lt.le h11.le hσ_neg.le
      let Z₁ : Set ℝ := {v ∈ Icc ε₁ 1 | apSigma Mn p₁ p₂ θ v = 0}
      by_cases hZ : Z₁.Nonempty
      · have hZ_bdd : BddBelow Z₁ := ⟨ε₁, fun _ hx => hx.1.1⟩
        have hZ_closed : IsClosed Z₁ := by
          have hcont : ContinuousOn (apSigma Mn p₁ p₂ θ) (Icc ε₁ 1) :=
            (apSigma_continuousOn Mn p₁ p₂ θ).mono (fun _ hx => hx.2)
          have hZeq : Z₁ = Icc ε₁ 1 ∩ (apSigma Mn p₁ p₂ θ) ⁻¹' {(0 : ℝ)} := by ext x; simp [Z₁]
          rw [hZeq]
          exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
        set w := sInf Z₁
        have hw_mem : w ∈ Z₁ := hZ_closed.csInf_mem hZ hZ_bdd
        have hε1_lt_w : ε₁ < w := lt_of_le_of_ne hw_mem.1.1 fun heq => by
          have := hw_mem.2; rw [← heq] at this; linarith
        have hneg_w : ∀ s ∈ Ioo ε₁ w, apSigma Mn p₁ p₂ θ s < 0 := fun s hs =>
          lt_of_le_of_ne (hle_top s ⟨hs.1.le, hs.2.le.trans hw_mem.1.2⟩) fun heq =>
            not_lt.mpr (csInf_le hZ_bdd ⟨⟨hs.1.le, hs.2.le.trans hw_mem.1.2⟩, heq⟩) hs.2
        have hconst_w := duopoly_ap_effDist_const_of_sigma_neg Mn hm p₁ p₂ hSR hε1_lt_w.le hw_mem.1.2 hneg_w
        rw [← hconst_w]
        rcases eq_or_lt_of_le hw_mem.1.2 with hw1 | hw_lt1
        · rw [hw1, vs_effDist_one]; exact (M.A_mem_Icc h11.le).2
        · have heq_w := duopoly_ap_eq_A_of_sigma_zero Mn hm p₁ p₂ hSR
            (hβbar_lt.le.trans hε1_lt_w.le) hw_lt1 hw_mem.2 w ⟨le_rfl, hw_lt1.le⟩
          rw [heq_w]
          change M.A ε₁ ≤ M.A w
          exact M.A_strictMonoOn.monotoneOn (by simpa [ha] using (⟨hε₀.le.trans h01.le, h11.le⟩ : ε₁ ∈ Icc (0 : ℝ) 1))
            (by simpa [ha] using (⟨(hε₀.le.trans h01.le).trans hε1_lt_w.le, hw_lt1.le⟩ : w ∈ Icc (0 : ℝ) 1)) hε1_lt_w.le
      · have hneg_all : ∀ s ∈ Ioo ε₁ 1, apSigma Mn p₁ p₂ θ s < 0 := fun s hs =>
          lt_of_le_of_ne (hle_top s ⟨hs.1.le, hs.2.le⟩) fun heq => hZ ⟨s, ⟨hs.1.le, hs.2.le⟩, heq⟩
        have hconst_1 := duopoly_ap_effDist_const_of_sigma_neg Mn hm p₁ p₂ hSR h11.le le_rfl hneg_all
        rw [vs_effDist_one] at hconst_1
        rw [← hconst_1]; exact (M.A_mem_Icc h11.le).2
    -- 4. Integral inequality on `[βbar, ε₁]`
    set G₀ := effDist Mn θ 0 ε₁
    have hG0_pos : 0 < G₀ := lt_of_lt_of_le (M.A_pos h11.le) hG0_ge_A
    have hG0_le1 : G₀ ≤ 1 := effDist_le_one θ 0 h11.le
    have hσ_diff := apSigma_sub Mn p₁ p₂ θ (hβbar_lt.le.trans h11.le) h11.le
    have hint_eq : ∫ t in βbar..ε₁,
        (alloc Mn (apMech p₁) (effDist Mn θ 0) t - alloc Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) t) =
        ∫ t in βbar..ε₁, (G₀ ^ (n - 1) - (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1)) := by
      apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le hβbar_lt.le] at ht; dsimp only
      rw [alloc_apMech_ge_β Mn p₁ _ ((le_max_left _ _).trans ht.1),
          alloc_apMech_ge_β Mn p₂ _ ((le_max_right _ _).trans ht.1),
          hMn_n, hG0_const t ht]
    have hRHS_bd : -apSigma Mn p₁ p₂ θ βbar ≤ G₀ ^ (n - 1) * (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) := by
      unfold apSigma
      have hs0_nn : 0 ≤ surplus Mn (apMech p₁) (effDist Mn θ 0) βbar :=
        intervalIntegral.integral_nonneg hβbar_nn fun u hu =>
          alloc_nonneg Mn _ _ (fun _ h => effDist_nonneg θ 0 h) (hu.2.trans (hβbar_lt.le.trans h11.le))
      have hs1_le : surplus Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) βbar ≤
          βbar * (effDist Mn θ (rivalIdx Mn) βbar) ^ (n - 1) := by
        unfold surplus
        have hx_β : alloc Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) βbar =
            (effDist Mn θ (rivalIdx Mn) βbar) ^ (n - 1) := by
          rw [alloc_apMech_ge_β Mn p₂ _ (le_max_right _ _), hMn_n]
        have hc : ∫ _ in (0 : ℝ)..βbar, alloc Mn (apMech p₂) (effDist Mn θ (rivalIdx Mn)) βbar =
            βbar * (effDist Mn θ (rivalIdx Mn) βbar) ^ (n - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hx_β]
        rw [← hc]
        exact intervalIntegral.integral_mono_on hβbar_nn
          (alloc_intervalIntegrable Mn _ _ (vs_effDist_monotoneOn θ (rivalIdx Mn))
            (fun _ h => effDist_nonneg θ (rivalIdx Mn) h) zero_le_one (hβbar_lt.le.trans h11.le))
          intervalIntegrable_const
          (fun u hu => vs_alloc_monotoneOn Mn _ _ (vs_effDist_monotoneOn θ (rivalIdx Mn))
            (fun _ h => effDist_nonneg θ (rivalIdx Mn) h)
            (hu.2.trans (hβbar_lt.le.trans h11.le)) (hβbar_lt.le.trans h11.le) hu.2)
      have hG1_le : effDist Mn θ (rivalIdx Mn) βbar ≤ G₀ * (1 - fmin * (ε₁ - ε₀)) := by
        have hsum := duopoly_effDist_sum Mn hm θ (hβbar_lt.le.trans h11.le)
        rw [hG0_const βbar ⟨le_rfl, hβbar_lt.le⟩] at hsum
        have hA_eq : M.A ε₁ = (1 + M.F ε₁) / 2 := by unfold Market.A; rw [hm]; push_cast; ring
        have hFgap : fmin * (ε₁ - ε₀) ≤ M.F ε₁ - M.F βbar := by
          have hFm : M.F βbar ≤ M.F ε₀ := M.F_monotoneOn_Iic (hβbar_lt.le.trans h11.le) (h01.le.trans h11.le) hβbar_le
          have hsub := M.F_sub_eq_integral (by linarith [ha] : M.a ≤ ε₀) h01.le h11.le
          have hlo : fmin * (ε₁ - ε₀) ≤ ∫ u in ε₀..ε₁, M.f u := by
            have hc' : ∫ _ in ε₀..ε₁, fmin = fmin * (ε₁ - ε₀) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
            rw [← hc']
            exact intervalIntegral.integral_mono_on h01.le intervalIntegrable_const
              ((hfc.mono (by rw [uIcc_of_le h01.le]; exact Icc_subset_Icc hε₀.le h11.le)).intervalIntegrable)
              (fun u hu => hf_lo u ⟨hε₀.le.trans hu.1, hu.2.trans h11.le⟩)
          linarith
        have hprod : fmin * (ε₁ - ε₀) * G₀ ≤ fmin * (ε₁ - ε₀) :=
          mul_le_of_le_one_right (mul_pos hfmin (sub_pos.mpr h01)).le hG0_le1
        change G₀ + effDist Mn θ (rivalIdx Mn) βbar = 1 + M.F βbar at hsum
        linarith only [hsum, hG0_ge_A, hA_eq, hFgap, hprod]
      have hpow_le : (effDist Mn θ (rivalIdx Mn) βbar) ^ (n - 1) ≤
          G₀ ^ (n - 1) * (1 - fmin * (ε₁ - ε₀)) ^ (n - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (effDist_nonneg θ (rivalIdx Mn) (hβbar_lt.le.trans h11.le)) hG1_le (n - 1)
      have hβ_le1 : βbar ≤ 1 := hβbar_lt.le.trans h11.le
      nlinarith [pow_nonneg (effDist_nonneg θ (rivalIdx Mn) (hβbar_lt.le.trans h11.le)) (n - 1)]
    have hLHS_bd : G₀ ^ (n - 1) * (((ε₁ - ε₀) / 2) * (1 - (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1))) ≤
        ∫ t in βbar..ε₁, (G₀ ^ (n - 1) - (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1)) := by
      have hcont_g : ContinuousOn (fun t => G₀ ^ (n - 1) - (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1))
          (Icc βbar ε₁) :=
        continuousOn_const.sub (((effDist_continuousOn θ (rivalIdx Mn)).pow _).mono (fun _ ht => ht.2.trans h11.le))
      have h0_mid : ε₀ ≤ (ε₀ + ε₁) / 2 := by linarith
      have hmid_le : (ε₀ + ε₁) / 2 ≤ ε₁ := by linarith
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont_g.mono (by rw [uIcc_of_le hβbar_le]; exact Icc_subset_Icc le_rfl h01.le)).intervalIntegrable)
        ((hcont_g.mono (by rw [uIcc_of_le h01.le]; exact Icc_subset_Icc hβbar_le le_rfl)).intervalIntegrable)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont_g.mono (by rw [uIcc_of_le h0_mid]; exact Icc_subset_Icc hβbar_le hmid_le)).intervalIntegrable)
        ((hcont_g.mono (by rw [uIcc_of_le hmid_le]; exact Icc_subset_Icc (hβbar_le.trans h0_mid) le_rfl)).intervalIntegrable)
      have hnn_all : ∀ t ∈ Icc βbar ε₁, 0 ≤ G₀ ^ (n - 1) - (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1) := by
        intro t ht
        have hsum := duopoly_effDist_sum Mn hm θ (ht.2.trans h11.le)
        rw [hG0_const t ht] at hsum
        have hA_eq : M.A ε₁ = (1 + M.F ε₁) / 2 := by unfold Market.A; rw [hm]; push_cast; ring
        have hFt_le : M.F t ≤ M.F ε₁ := M.F_monotoneOn_Iic (ht.2.trans h11.le) h11.le ht.2
        have hG1_le_G0 : effDist Mn θ (rivalIdx Mn) t ≤ G₀ := by
          change G₀ + effDist Mn θ (rivalIdx Mn) t = 1 + M.F t at hsum
          linarith only [hsum, hG0_ge_A, hA_eq, hFt_le]
        exact sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ (rivalIdx Mn) (ht.2.trans h11.le)) hG1_le_G0 _)
      have hnn1 : 0 ≤ ∫ t in βbar..ε₀, (G₀ ^ (n - 1) - (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1)) :=
        intervalIntegral.integral_nonneg hβbar_le fun t ht => hnn_all t ⟨ht.1, ht.2.trans h01.le⟩
      have hnn3 : 0 ≤ ∫ t in ((ε₀ + ε₁) / 2)..ε₁, (G₀ ^ (n - 1) - (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1)) :=
        intervalIntegral.integral_nonneg hmid_le fun t ht => hnn_all t ⟨by linarith [ht.1], ht.2⟩
      have hmid_bd : G₀ ^ (n - 1) * (((ε₁ - ε₀) / 2) * (1 - (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1))) ≤
          ∫ t in ε₀..((ε₀ + ε₁) / 2), (G₀ ^ (n - 1) - (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1)) := by
        have hc : ∫ _ in ε₀..((ε₀ + ε₁) / 2),
            G₀ ^ (n - 1) * (1 - (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1)) =
            G₀ ^ (n - 1) * (((ε₁ - ε₀) / 2) * (1 - (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hc]
        apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hcont_g.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc hβbar_le hmid_le)).intervalIntegrable)
        intro t ht
        have hsum := duopoly_effDist_sum Mn hm θ (ht.2.trans (hmid_le.trans h11.le))
        rw [hG0_const t ⟨hβbar_le.trans ht.1, ht.2.trans hmid_le⟩] at hsum
        have hA_eq : M.A ε₁ = (1 + M.F ε₁) / 2 := by unfold Market.A; rw [hm]; push_cast; ring
        have hFgap_t : fmin * (ε₁ - ε₀) / 2 ≤ M.F ε₁ - M.F t := by
          have hFt_le : M.F t ≤ M.F ((ε₀ + ε₁) / 2) :=
            M.F_monotoneOn_Iic (ht.2.trans (hmid_le.trans h11.le)) (hmid_le.trans h11.le) ht.2
          have hsub := M.F_sub_eq_integral (by linarith [ha] : M.a ≤ (ε₀ + ε₁) / 2) hmid_le h11.le
          have hlo : fmin * (ε₁ - ε₀) / 2 ≤ ∫ u in ((ε₀ + ε₁) / 2)..ε₁, M.f u := by
            have hc' : ∫ _ in ((ε₀ + ε₁) / 2)..ε₁, fmin = fmin * (ε₁ - ε₀) / 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            rw [← hc']
            exact intervalIntegral.integral_mono_on hmid_le intervalIntegrable_const
              ((hfc.mono (by rw [uIcc_of_le hmid_le]; exact Icc_subset_Icc (by linarith) h11.le)).intervalIntegrable)
              (fun u hu => hf_lo u ⟨by linarith [hu.1], hu.2.trans h11.le⟩)
          linarith
        have hG1_le : effDist Mn θ (rivalIdx Mn) t ≤ G₀ * (1 - fmin * (ε₁ - ε₀) / 2) := by
          have hprod : (fmin * (ε₁ - ε₀) / 2) * G₀ ≤ fmin * (ε₁ - ε₀) / 2 :=
            mul_le_of_le_one_right (by positivity) hG0_le1
          change G₀ + effDist Mn θ (rivalIdx Mn) t = 1 + M.F t at hsum
          linarith only [hsum, hG0_ge_A, hA_eq, hFgap_t, hprod]
        have hpow_le : (effDist Mn θ (rivalIdx Mn) t) ^ (n - 1) ≤
            G₀ ^ (n - 1) * (1 - fmin * (ε₁ - ε₀) / 2) ^ (n - 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (effDist_nonneg θ (rivalIdx Mn) (ht.2.trans (hmid_le.trans h11.le))) hG1_le _
        linarith
      linarith only [hsp1, hsp2, hnn1, hnn3, hmid_bd]
    have hstrict := mul_lt_mul_of_pos_left hineq (pow_pos hG0_pos (n - 1))
    linarith only [hσ_neg, hσ_diff, hint_eq, hRHS_bd, hLHS_bd, hstrict]
  -- Conclude by symmetry (`swapVisit`)!
  refine ⟨max N₂ 2, le_max_right _ _, fun n hn p₁ p₂ hp1 hp2 θ hSR v hv => ?_⟩
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) hn
  have h1 := hnot_neg n hn2 p₁ p₂ hp1 hp2 θ hSR
  have h2 := hnot_neg n hn2 p₂ p₁ hp2 hp1 (swapVisit (M.br_atN n) hm θ) (isSR_swapVisit (M.br_atN n) hm p₁ p₂ hSR)
  rw [apSigma_swapVisit (M.br_atN n) hm] at h2
  have hσ0 : apSigma (M.br_atN n) p₁ p₂ θ ε₁ = 0 := by linarith
  exact duopoly_ap_eq_A_of_sigma_zero (M.br_atN n) hm p₁ p₂ hSR
    (max_le (hp1.trans h01.le) (hp2.trans h01.le)) h11 hσ0 v hv

/-- **Step B2 (Uniform Upper Bound via `apRevFormula` Cancellation)**:
Whenever `p₁.β, p₂.β ≤ ε₀`, `w₁ ∈ (ε₁, (ε₁ + ε₂)/2)` solves `apCutoffPhi M p₂ ε₁ n w₁ = 0`,
and seller 0's effective distribution in `(p₁, p₂)` equals `M.A` on `[ε₁, 1]`, we have
`apRev (M.br_atN n) hm p₁ p₂ - apRev (M.br_atN n) hm (SPA ε₁) p₂ ≤ 2 n A((ε₁ + ε₂)/2)^(n - 1)`. -/
private lemma apRev_bottom_upper_bound (M : Market) (hm : M.m = 2) (ha : M.a = 0)
    {n : ℕ} (hn : 2 ≤ n) {ε₀ ε₁ ε₂ w₁ : ℝ}
    (hε₀ : 0 < ε₀) (h01 : ε₀ < ε₁) (h12 : ε₁ < ε₂) (h21 : ε₂ < 1)
    (h10 : 0 ≤ ε₁) (h11 : ε₁ ≤ 1)
    (p₁ p₂ : APParam) (hp1 : p₁.β ≤ ε₀) (hp2 : p₂.β ≤ ε₀)
    (hw1_oo : w₁ ∈ Ioo ε₁ ((ε₁ + ε₂) / 2)) (hw1_lt1 : w₁ < 1)
    (hphi1 : apCutoffPhi M p₂ ε₁ n w₁ = 0)
    (htop : ∀ θ : VisitStrategy (M.br_atN n),
      IsSR (M.br_atN n) (duopolyAPProfile (M.br_atN n) hm p₁ p₂) θ →
      ∀ v ∈ Icc ε₁ 1, effDist (M.br_atN n) θ 0 v = M.A v) :
    apRev (M.br_atN n) hm p₁ p₂ - apRev (M.br_atN n) hm (APParam.spa ε₁ h10 h11) p₂ ≤
      2 * (n : ℝ) * br_Ah M ((ε₁ + ε₂) / 2) ^ (n - 1) := by
  set Mn := M.br_atN n
  have hMn_n : Mn.n = n := M.br_atN_n hn
  have hrev_spa := (spa_ap_isSR_of_cutoff M hm ha hn p₂ h10 (h12.trans h21)
    (lt_of_le_of_lt hp2 h01) hw1_oo.1 hw1_lt1 hphi1).2
  set θ := (exists_duopoly_ap_isSR Mn hm p₁ p₂).choose
  have hSR : IsSR Mn (duopolyAPProfile Mn hm p₁ p₂) θ :=
    (exists_duopoly_ap_isSR Mn hm p₁ p₂).choose_spec
  have hrev_p1 : apRev Mn hm p₁ p₂ = apRevFormula Mn p₁ (effDist Mn θ 0) := by
    rw [← apRev_eq_sellerRev Mn hm p₁ p₂ hSR, sellerRev_apMech]
  rw [hrev_p1, hrev_spa]
  unfold apRevFormula apSpaRevOfW
  rw [hMn_n]
  have hbal : apPoolP M p₂ n w₁ = (w₁ - ε₁) * br_Ah M w₁ ^ (n - 1) := by
    unfold apCutoffPhi at hphi1; linarith
  rw [hbal]
  set G := effDist Mn θ 0
  have hβ1_le_w1 : p₁.β ≤ w₁ := hp1.trans (h01.le.trans hw1_oo.1.le)
  have hG_top : ∀ v ∈ Icc w₁ 1, G v = br_Ah M v := fun v hv => by
    have h := htop θ hSR v ⟨hw1_oo.1.le.trans hv.1, hv.2⟩
    rwa [br_A_eq M hm v] at h
  let hfun : ℝ → ℝ := fun v => (n : ℝ) * (G v) ^ (n - 1) - ((n : ℝ) - 1) * (G v) ^ n
  have hcont_h : ContinuousOn hfun (Icc 0 1) :=
    ((continuousOn_const.mul ((effDist_continuousOn θ 0).pow _)).sub
      (continuousOn_const.mul ((effDist_continuousOn θ 0).pow _))).mono (fun _ hv => hv.2)
  have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_h.mono (by rw [uIcc_of_le hβ1_le_w1]; exact Icc_subset_Icc p₁.hβ0 hw1_lt1.le)).intervalIntegrable)
    ((hcont_h.mono (by rw [uIcc_of_le hw1_lt1.le]; exact Icc_subset_Icc (h10.trans hw1_oo.1.le) le_rfl)).intervalIntegrable)
  have hhi_eq : ∫ v in w₁..1, hfun v =
      ∫ v in w₁..1, ((n : ℝ) * br_Ah M v ^ (n - 1) - ((n : ℝ) - 1) * br_Ah M v ^ n) := by
    apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le hw1_lt1.le] at hv
    dsimp only [hfun]; rw [hG_top v hv]
  -- Nonpositivity of each leftover term from `p₁`
  have hT13 : (n : ℝ) * p₁.r * poolAvg n (G p₁.r) (G p₁.β) * (G p₁.β - G p₁.r) - p₁.β * (G p₁.β) ^ n ≤ 0 := by
    have hpool := mul_poolAvg_mul_sub (by omega : 1 ≤ n) (G p₁.r) (G p₁.β)
    have hrew : (n : ℝ) * p₁.r * poolAvg n (G p₁.r) (G p₁.β) * (G p₁.β - G p₁.r) =
        p₁.r * ((n : ℝ) * poolAvg n (G p₁.r) (G p₁.β) * (G p₁.β - G p₁.r)) := by ring
    rw [hrew, hpool]
    have h1 : 0 ≤ (G p₁.r) ^ n := pow_nonneg (effDist_nonneg θ 0 p₁.hr1) n
    have h2 : 0 ≤ (G p₁.β) ^ n := pow_nonneg (effDist_nonneg θ 0 p₁.hβ1) n
    nlinarith [p₁.hr0, p₁.hrβ]
  have hT2 : 0 ≤ (n : ℝ) * (p₁.β - p₁.r) * poolAvg n (G p₁.r) (G p₁.β) * (1 - G p₁.β) := by
    have hpool_nn := poolAvg_nonneg hn (effDist_nonneg θ 0 p₁.hr1) (effDist_nonneg θ 0 p₁.hβ1)
    have h1G : 0 ≤ 1 - G p₁.β := by linarith [effDist_le_one θ 0 p₁.hβ1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr p₁.hrβ)) hpool_nn) h1G
  have hT4 : 0 ≤ ∫ v in p₁.β..w₁, hfun v := by
    apply intervalIntegral.integral_nonneg hβ1_le_w1
    intro v hv
    have hGv0 : 0 ≤ G v := effDist_nonneg θ 0 (hv.2.trans hw1_lt1.le)
    have hGv1 : G v ≤ 1 := effDist_le_one θ 0 (hv.2.trans hw1_lt1.le)
    have hpow : G v ^ n = G v ^ (n - 1) * G v := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [hfun]; rw [hpow]
    have h1 : G v ^ (n - 1) * G v ≤ G v ^ (n - 1) :=
      mul_le_of_le_one_right (pow_nonneg hGv0 (n - 1)) hGv1
    have h2 : ((n : ℝ) - 1) * (G v ^ (n - 1) * G v) ≤ ((n : ℝ) - 1) * G v ^ (n - 1) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith only [h2, pow_nonneg hGv0 (n - 1)]
  -- Bound the two positive terms from `SPA(ε₁)`
  have hAw1_nn : 0 ≤ br_Ah M w₁ := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hw1_lt1.le).1]
  have hAw1_le1 : br_Ah M w₁ ≤ 1 := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hw1_lt1.le).2]
  have hAw1_le_mid : br_Ah M w₁ ≤ br_Ah M ((ε₁ + ε₂) / 2) := by
    unfold br_Ah
    linarith [M.F_monotoneOn_Iic hw1_lt1.le (by linarith : (ε₁ + ε₂) / 2 ≤ 1) hw1_oo.2.le]
  have hpow_mid : br_Ah M w₁ ^ (n - 1) ≤ br_Ah M ((ε₁ + ε₂) / 2) ^ (n - 1) :=
    pow_le_pow_left₀ hAw1_nn hAw1_le_mid (n - 1)
  have hT5 : w₁ * br_Ah M w₁ ^ n ≤ (n : ℝ) * br_Ah M w₁ ^ (n - 1) := by
    have hApow : br_Ah M w₁ ^ n = br_Ah M w₁ ^ (n - 1) * br_Ah M w₁ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hApow]
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : w₁ * br_Ah M w₁ ≤ (n : ℝ) := by nlinarith [h10, hw1_oo.1, hw1_lt1]
    nlinarith [pow_nonneg hAw1_nn (n - 1)]
  have hT6 : (n : ℝ) * ((1 - M.F w₁) / 2) * ((w₁ - ε₁) * br_Ah M w₁ ^ (n - 1)) ≤
      (n : ℝ) * br_Ah M w₁ ^ (n - 1) := by
    have hq_nn : 0 ≤ (1 - M.F w₁) / 2 := by linarith [(M.F_mem_Icc_Iic hw1_lt1.le).2]
    have hq_le1 : (1 - M.F w₁) / 2 ≤ 1 := by linarith [(M.F_mem_Icc_Iic hw1_lt1.le).1]
    have hwr_le1 : w₁ - ε₁ ≤ 1 := by linarith [h10, hw1_lt1]
    have hprod : ((1 - M.F w₁) / 2) * (w₁ - ε₁) ≤ 1 := by nlinarith [hw1_oo.1]
    have h1 := mul_le_mul_of_nonneg_right hprod (pow_nonneg hAw1_nn (n - 1))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ))
    linarith only [h2, show (n : ℝ) * ((1 - M.F w₁) / 2) * ((w₁ - ε₁) * br_Ah M w₁ ^ (n - 1)) =
      (n : ℝ) * (((1 - M.F w₁) / 2) * (w₁ - ε₁) * br_Ah M w₁ ^ (n - 1)) by ring,
      show (n : ℝ) * (1 * br_Ah M w₁ ^ (n - 1)) = (n : ℝ) * br_Ah M w₁ ^ (n - 1) by ring]
  change ((n : ℝ) * p₁.r * poolAvg n (G p₁.r) (G p₁.β) * (G p₁.β - G p₁.r) -
    (n : ℝ) * (p₁.β - p₁.r) * poolAvg n (G p₁.r) (G p₁.β) * (1 - G p₁.β) + 1 -
    p₁.β * G p₁.β ^ n - ∫ v in p₁.β..1, hfun v) - _ ≤ _
  rw [← hsp, hhi_eq]
  nlinarith only [hT13, hT2, hT4, hT5, hT6, hpow_mid, show (0 : ℝ) ≤ (n : ℝ) by positivity]

/-- **Uniform Exponential Deviation Gain of `SPA(ε₂)` over all `(p₁, p₂)` with `p₁.β, p₂.β ≤ ε₀`**:
When `M.m = 2`, `M.a = 0`, and `0 < ε₀ < ε₂ < v2Inf M`, there exist `c₀ > 0` and `N₀ ≥ 2` such
that for every `n ≥ N₀` and every `p₁, p₂ : APParam` with `p₁.β ≤ ε₀` and `p₂.β ≤ ε₀`,
`c₀ * (M.A ε₂)^n ≤ apRev (M.br_atN n) hm (APParam.spa ε₂ ...) p₂ - apRev (M.br_atN n) hm p₁ p₂`. -/
theorem apRev_bottom_dev_gain (M : Market) (hm : M.m = 2) (ha : M.a = 0)
    {ε₀ ε₂ : ℝ} (hε₀ : 0 < ε₀) (h02 : ε₀ < ε₂) (h2inf : ε₂ < v2Inf M)
    (h20 : 0 ≤ ε₂ := by linarith)
    (h21 : ε₂ ≤ 1 := by linarith [(v2Inf_mem_Ioo M hm ha).2]) :
    ∃ c₀ > 0, ∃ N₀ ≥ 2, ∀ n ≥ N₀, ∀ (p₁ p₂ : APParam), p₁.β ≤ ε₀ → p₂.β ≤ ε₀ →
      c₀ * (M.A ε₂) ^ n ≤
        apRev (M.br_atN n) hm (APParam.spa ε₂ h20 h21) p₂ - apRev (M.br_atN n) hm p₁ p₂ := by
  have hv2_lt1 : v2Inf M < 1 := (v2Inf_mem_Ioo M hm ha).2
  have h2_lt1 : ε₂ < 1 := h2inf.trans hv2_lt1
  set ε₁ := (ε₀ + ε₂) / 2
  have h01 : ε₀ < ε₁ := by dsimp [ε₁]; linarith
  have h12 : ε₁ < ε₂ := by dsimp [ε₁]; linarith
  have h10 : 0 ≤ ε₁ := by linarith
  have h11 : ε₁ ≤ 1 := by linarith
  obtain ⟨c, hc, N₁, hN₁_2, hB1⟩ := apRev_spa_step_gain M hm ha hε₀ h02 h2inf h10 h11 h20 h21
  obtain ⟨N₂, hN₂_2, hB2⟩ := duopoly_ap_bottom_top_eq_A M hm ha hε₀ h01 (h12.trans h2_lt1)
  -- Exponential domination: `c * A(ε₂)^n - c * A(mid)^n - 2 n A(mid)^(n-1) ≥ (c / 2) * A(ε₂)^n`
  set mid := (ε₁ + ε₂) / 2
  have hmid0 : 0 ≤ mid := by dsimp [mid]; linarith
  have hmid_lt2 : mid < ε₂ := by dsimp [mid]; linarith
  have hmid_le1 : mid ≤ 1 := hmid_lt2.le.trans h21
  have hAmid_pos : 0 < br_Ah M mid := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic hmid_le1).1]
  have hA2_pos : 0 < br_Ah M ε₂ := by unfold br_Ah; linarith [(M.F_mem_Icc_Iic h21).1]
  have hAmid_lt2 : br_Ah M mid < br_Ah M ε₂ := by
    unfold br_Ah
    have hlt := M.F_strictMonoOn (by simpa [ha] using (⟨hmid0, hmid_le1⟩ : mid ∈ Icc (0 : ℝ) 1))
      (by simpa [ha] using (⟨h20, h21⟩ : ε₂ ∈ Icc (0 : ℝ) 1)) hmid_lt2
    linarith
  set ρ := br_Ah M mid / br_Ah M ε₂
  have hρ_pos : 0 < ρ := div_pos hAmid_pos hA2_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hA2_pos).mpr hAmid_lt2
  have hdom_lim : Tendsto (fun n : ℕ =>
      c * ρ ^ n + (2 / br_Ah M mid) * ((n : ℝ) * ρ ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c * ρ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).const_mul c
    have h2 : Tendsto (fun n : ℕ => (2 / br_Ah M mid) * ((n : ℝ) * ρ ^ n)) atTop (𝓝 0) := by
      have h := (tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := ρ) hρ_pos.le hρ_lt1).const_mul
        (2 / br_Ah M mid)
      simpa only [pow_one, mul_zero] using h
    simpa using h1.add h2
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (hdom_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c / 2)))
  refine ⟨c / 2, by positivity, max (max N₁ N₂) (max N₃ 2),
    le_trans (le_max_right N₃ 2) (le_max_right _ _), fun n hn p₁ p₂ hp1 hp2 => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_ge2 : 2 ≤ n := le_trans (le_max_right N₃ 2) (le_trans (le_max_right _ _) hn)
  obtain ⟨⟨w₁, hw1_oo, hw1_lt1, hphi1⟩, hstep1⟩ := hB1 n hn1 p₂ hp2
  have hstep2 := apRev_bottom_upper_bound M hm ha hn_ge2 hε₀ h01 h12 h2_lt1 h10 h11 p₁ p₂ hp1 hp2
    hw1_oo hw1_lt1 hphi1 (hB2 n hn2 p₁ p₂ hp1 hp2)
  have hdom_n := hN₃ n hn3
  have hmul_A2 := mul_le_mul_of_nonneg_right hdom_n (pow_nonneg hA2_pos.le n)
  have hpow_mid : br_Ah M mid ^ n = br_Ah M mid * br_Ah M mid ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have heq_dom : (c * ρ ^ n + 2 / br_Ah M mid * ((n : ℝ) * ρ ^ n)) * br_Ah M ε₂ ^ n =
      c * br_Ah M mid ^ n + 2 * (n : ℝ) * br_Ah M mid ^ (n - 1) := by
    dsimp [ρ]; rw [div_pow]
    field_simp [(pow_pos hA2_pos n).ne', hAmid_pos.ne']
    rw [hpow_mid]; ring
  rw [br_A_eq M hm ε₂]
  linarith only [hstep1, hstep2, hmul_A2, heq_dom]

/-- **Theorem 7(ii), Part B (`thm_mixed_largen_bottom_support`)**:
When `M.m = 2` and `M.a = 0`, for every `0 < ε₀ < ε₂ < v2Inf M`, there exist `c' > 0` and
`N₀ ≥ 2` such that for every `n ≥ N₀` and EVERY symmetric mixed asking-price equilibrium `σ`
of `(M.br_atN n)`,
`ENNReal.ofReal (c' * (M.A ε₂) ^ n) ≤ (σ : Measure APParam) {p : APParam | ε₀ < p.β}`
and strictly `0 < (σ : Measure APParam) {p : APParam | ε₀ < p.β}`. -/
theorem thm_mixed_largen_bottom_support (M : Market) (hm : M.m = 2) (ha : M.a = 0)
    {ε₀ ε₂ : ℝ} (hε₀ : 0 < ε₀) (h02 : ε₀ < ε₂) (h2inf : ε₂ < v2Inf M) :
    ∃ c' > 0, ∃ N₀ ≥ 2, ∀ n ≥ N₀, ∀ σ : ProbabilityMeasure APParam,
      IsSymMixedAPEq (M.br_atN n) hm σ →
      ENNReal.ofReal (c' * (M.A ε₂) ^ n) ≤ (σ : Measure APParam) {p : APParam | ε₀ < p.β} ∧
      0 < (σ : Measure APParam) {p : APParam | ε₀ < p.β} := by
  have h20 : 0 ≤ ε₂ := by linarith
  have h21 : ε₂ ≤ 1 := by linarith [(v2Inf_mem_Ioo M hm ha).2]
  obtain ⟨c₀, hc₀, N₀, hN₀_2, hgain⟩ := apRev_bottom_dev_gain M hm ha hε₀ h02 h2inf h20 h21
  set c' := c₀ / (1 + c₀)
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hc'_lt1 : c' < 1 := by dsimp [c']; rw [div_lt_one (by linarith)]; linarith
  refine ⟨c', hc', N₀, hN₀_2, fun n hn σ hEq => ?_⟩
  set Mn := M.br_atN n
  set S_hi : Set APParam := {p : APParam | ε₀ < p.β}
  set S_lo : Set APParam := {p : APParam | p.β ≤ ε₀}
  have hS_hi_meas : MeasurableSet S_hi :=
    (isOpen_lt continuous_const APParam.continuous_β).measurableSet
  have hS_lo_eq : S_lo = S_hiᶜ := by ext p; simp [S_lo, S_hi]
  have hS_lo_meas : MeasurableSet S_lo := by rw [hS_lo_eq]; exact hS_hi_meas.compl
  have hA2_pos : 0 < M.A ε₂ := M.A_pos h21
  have hA2_le1 : M.A ε₂ ≤ 1 := (M.A_mem_Icc h21).2
  have htarget_pos : 0 < c' * (M.A ε₂) ^ n := mul_pos hc' (pow_pos hA2_pos n)
  have htarget_enn_pos : 0 < ENNReal.ofReal (c' * (M.A ε₂) ^ n) := ENNReal.ofReal_pos.mpr htarget_pos
  suffices hbound : ENNReal.ofReal (c' * (M.A ε₂) ^ n) ≤ (σ : Measure APParam) S_hi from
    ⟨hbound, lt_of_lt_of_le htarget_enn_pos hbound⟩
  have hμ_hi_le1 : (σ : Measure APParam) S_hi ≤ 1 := by
    calc (σ : Measure APParam) S_hi ≤ (σ : Measure APParam) Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hμ_hi_ne_top : (σ : Measure APParam) S_hi ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hμ_hi_le1
  have hμ_lo_eq : (σ : Measure APParam) S_lo = 1 - (σ : Measure APParam) S_hi := by
    rw [hS_lo_eq, measure_compl hS_hi_meas hμ_hi_ne_top, measure_univ]
  set p_n := ((σ : Measure APParam) S_hi).toReal
  have hp_n_ofReal : ENNReal.ofReal p_n = (σ : Measure APParam) S_hi :=
    ENNReal.ofReal_toReal hμ_hi_ne_top
  have hp_n_nn : 0 ≤ p_n := ENNReal.toReal_nonneg
  have hp_n_le1 : p_n ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hμ_hi_le1
    simpa using this
  -- Case split on whether `S_lo` has measure zero (`p_n = 1`) or positive measure (`p_n < 1`)
  by_cases hlo_zero : (σ : Measure APParam) S_lo = 0
  · have hhi_one : (σ : Measure APParam) S_hi = 1 := by
      have hsum : (σ : Measure APParam) S_hi + (σ : Measure APParam) S_lo = 1 := by
        rw [hS_lo_eq, measure_add_measure_compl hS_hi_meas, measure_univ]
      rw [hlo_zero, add_zero] at hsum; exact hsum
    rw [hhi_one]
    have hle1 : c' * (M.A ε₂) ^ n ≤ 1 := by
      calc c' * (M.A ε₂) ^ n ≤ 1 * 1 := mul_le_mul hc'_lt1.le (pow_le_one₀ hA2_pos.le hA2_le1)
            (pow_nonneg hA2_pos.le n) zero_le_one
        _ = 1 := one_mul 1
    exact (ENNReal.ofReal_le_ofReal hle1).trans_eq ENNReal.ofReal_one
  · -- `S_lo` has positive `σ`-measure → find `p₁ ∈ S_lo` attaining `mixedAPRev Mn hm σ`!
    let U : APParam → ℝ := fun p₁ => ∫ p₂, apRev Mn hm p₁ p₂ ∂(σ : Measure APParam)
    set v_n := mixedAPRev Mn hm σ
    have hU_cont : Continuous U := continuous_integral_apParam σ (apRev_continuous Mn hm)
    have hU_int : Integrable U (σ : Measure APParam) := continuous_integrable_of_compact hU_cont
    have hdiff_nn : ∀ p₁ : APParam, 0 ≤ v_n - U p₁ := fun p₁ => sub_nonneg.mpr (hEq p₁)
    have hdiff_int0 : ∫ p₁, (v_n - U p₁) ∂(σ : Measure APParam) = 0 := by
      rw [integral_sub (integrable_const v_n) hU_int]
      have hc_int : ∫ _ : APParam, v_n ∂(σ : Measure APParam) = v_n := by
        simp [Measure.real, measure_univ]
      rw [hc_int]; dsimp [v_n, mixedAPRev, U]; ring
    have hae_zero : ∀ᵐ p₁ ∂(σ : Measure APParam), v_n - U p₁ = 0 :=
      (integral_eq_zero_iff_of_nonneg hdiff_nn ((integrable_const v_n).sub hU_int)).mp hdiff_int0
    have hex_p1 : ∃ p₁ ∈ S_lo, U p₁ = v_n := by
      by_contra hnone; push Not at hnone
      have hsub : S_lo ⊆ {p₁ : APParam | ¬ v_n - U p₁ = 0} := fun p₁ hp₁ h0 =>
        hnone p₁ hp₁ (by linarith)
      exact hlo_zero (measure_mono_null hsub hae_zero)
    obtain ⟨p₁, hp1_lo, hUp1⟩ := hex_p1
    -- Compare `p_dev = SPA(ε₂)` against `p₁` by splitting the `σ`-integral over `S_lo` and `S_hi`
    let p_dev := APParam.spa ε₂ h20 h21
    have hEq_dev : U p_dev ≤ v_n := hEq p_dev
    have hdev_le : U p_dev - U p₁ ≤ 0 := by linarith only [hEq_dev, hUp1]
    have hi_dev : Integrable (fun p₂ => apRev Mn hm p_dev p₂) (σ : Measure APParam) :=
      continuous_integrable_of_compact (continuous_curry_right (apRev_continuous Mn hm) p_dev)
    have hi_p1 : Integrable (fun p₂ => apRev Mn hm p₁ p₂) (σ : Measure APParam) :=
      continuous_integrable_of_compact (continuous_curry_right (apRev_continuous Mn hm) p₁)
    have hi_diff : Integrable (fun p₂ => apRev Mn hm p_dev p₂ - apRev Mn hm p₁ p₂) (σ : Measure APParam) :=
      hi_dev.sub hi_p1
    have hsplit : U p_dev - U p₁ =
        (∫ p₂ in S_lo, (apRev Mn hm p_dev p₂ - apRev Mn hm p₁ p₂) ∂(σ : Measure APParam)) +
        (∫ p₂ in S_hi, (apRev Mn hm p_dev p₂ - apRev Mn hm p₁ p₂) ∂(σ : Measure APParam)) := by
      dsimp only [U]
      rw [← integral_sub hi_dev hi_p1, ← integral_add_compl hS_lo_meas hi_diff]
      have hcompl : S_loᶜ = S_hi := by rw [hS_lo_eq, compl_compl]
      rw [hcompl]
    have hlo_real : (σ : Measure APParam).real S_lo = 1 - p_n := by
      rw [Measure.real, hμ_lo_eq, ENNReal.toReal_sub_of_le hμ_hi_le1 ENNReal.one_ne_top]
      simp [p_n]
    have hhi_real : (σ : Measure APParam).real S_hi = p_n := rfl
    have hI_lo : (1 - p_n) * (c₀ * (M.A ε₂) ^ n) ≤
        ∫ p₂ in S_lo, (apRev Mn hm p_dev p₂ - apRev Mn hm p₁ p₂) ∂(σ : Measure APParam) := by
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hi_diff.integrableOn hS_lo_meas (fun p₂ hp₂ => hgain n hn p₁ p₂ hp1_lo hp₂)
      rw [setIntegral_const, smul_eq_mul, hlo_real] at hmono
      exact hmono
    have hI_hi : -p_n ≤
        ∫ p₂ in S_hi, (apRev Mn hm p_dev p₂ - apRev Mn hm p₁ p₂) ∂(σ : Measure APParam) := by
      have hmono := setIntegral_mono_on (integrableOn_const (C := (-1 : ℝ)) (hs := measure_ne_top _ _))
        hi_diff.integrableOn hS_hi_meas (fun p₂ _ => by
          linarith [apRev_nonneg Mn hm p_dev p₂, apRev_le_one Mn hm p₁ p₂])
      rw [setIntegral_const, smul_eq_mul, hhi_real] at hmono
      linarith
    -- Deduce `p_n ≥ c' * (M.A ε₂)^n`
    have hp_n_ge : c' * (M.A ε₂) ^ n ≤ p_n := by
      have h1 : (1 - p_n) * (c₀ * (M.A ε₂) ^ n) ≤ p_n := by linarith only [hdev_le, hsplit, hI_lo, hI_hi]
      have h2 : c₀ * (M.A ε₂) ^ n ≤ p_n * (1 + c₀ * (M.A ε₂) ^ n) := by linarith
      have h3 : 1 + c₀ * (M.A ε₂) ^ n ≤ 1 + c₀ := by
        have := mul_le_mul_of_nonneg_left (pow_le_one₀ hA2_pos.le hA2_le1 (n := n)) hc₀.le
        linarith
      have h4 : c₀ * (M.A ε₂) ^ n ≤ p_n * (1 + c₀) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hp_n_nn)
      dsimp [c']; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact h4
    rw [← hp_n_ofReal]
    exact ENNReal.ofReal_le_ofReal hp_n_ge

end BottomSupport

/-! ### Section 4: Bundled Main-Paper Theorem 7(ii) (`thm_mixed_largen`) -/

section BundledTheorem7ii

/-- **Main-Paper Theorem 7(ii) (`thm:largen_res`, Part (ii))**:
Large-`n` convergence and persistent bottom support of duopoly symmetric mixed asking-price
equilibria. Given any duopoly base market `M` (`hm : M.m = 2`) and any sequence
`σ : ℕ → ProbabilityMeasure APParam` of symmetric mixed asking-price equilibria of `M.br_atN n`
(for `n ≥ 2`):
1. `mixedAPRev → 1`, `mixedAPBS → 0`, and `mixedAPWelfare → 2` as `n → ∞`.
2. When `M.a = 0`, `v2Inf M ∈ (0, 1)`, and for every `0 < ε₀ < ε₂ < v2Inf M`, there exist
   `c' > 0` and `N₀ ≥ 2` such that for all `n ≥ N₀`,
   `ENNReal.ofReal (c' * (M.A ε₂) ^ n) ≤ (σ n : Measure APParam) {p : APParam | ε₀ < p.β}`
   (in particular `0 < (σ n : Measure APParam) {p : APParam | ε₀ < p.β}`). -/
theorem thm_mixed_largen (M : Market) (hm : M.m = 2)
    (σ : ℕ → ProbabilityMeasure APParam)
    (hσ : ∀ n ≥ 2, IsSymMixedAPEq (M.br_atN n) hm (σ n)) :
    (Tendsto (fun n => mixedAPRev (M.br_atN n) hm (σ n)) atTop (𝓝 1) ∧
     Tendsto (fun n => mixedAPBS (M.br_atN n) hm (σ n)) atTop (𝓝 0) ∧
     Tendsto (fun n => mixedAPWelfare (M.br_atN n) hm (σ n)) atTop (𝓝 2)) ∧
    (M.a = 0 →
      (0 < v2Inf M ∧ v2Inf M < 1) ∧
      ∀ ε₀ ε₂ : ℝ, 0 < ε₀ → ε₀ < ε₂ → ε₂ < v2Inf M →
        ∃ c' > 0, ∃ N₀ ≥ 2, ∀ n ≥ N₀,
          ENNReal.ofReal (c' * (M.A ε₂) ^ n) ≤
            (σ n : Measure APParam) {p : APParam | ε₀ < p.β} ∧
          0 < (σ n : Measure APParam) {p : APParam | ε₀ < p.β}) := by
  refine ⟨thm_mixed_largen_convergence M hm σ hσ, fun ha => ⟨v2Inf_mem_Ioo M hm ha, ?_⟩⟩
  intro ε₀ ε₂ hε₀ h02 h2inf
  obtain ⟨c', hc', N₀, hN₀_2, hsupp⟩ := thm_mixed_largen_bottom_support M hm ha hε₀ h02 h2inf
  exact ⟨c', hc', N₀, hN₀_2, fun n hn => hsupp n hn (σ n) (hσ n (le_trans hN₀_2 hn))⟩

end BundledTheorem7ii

end AuctionCompetition

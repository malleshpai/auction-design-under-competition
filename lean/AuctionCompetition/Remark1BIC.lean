import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.Cournot
import AuctionCompetition.CoveredMarkets
import AuctionCompetition.Integration
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Remark 1: Arbitrary Anonymous BIC Deviations in Covered Markets

This file formalizes **Lemma R5.1 (`lem_redform`, Reduced-Form Reduction for Arbitrary Anonymous
Mechanisms)** and the **End-to-End Remark 1 (`end_to_end_remark1_bic`)** of Mallesh M. Pai,
*Auction Design under Competition* (`paper/auction-design-under-competition.tex`, Appendix B,
and `paper/supplementary-referee-defense.tex`, Section R5.1).

## Main Definitions and Results

1. `AnonymousBICMech M`: An arbitrary anonymous single-unit mechanism with nonempty message
   space `Msg`, interim message allocations `xHat : Msg → [0, 1]` and payments `pHat : Msg → ℝ`
   (allowing arbitrary dependence on realized visitor count, ex-post randomization, and entry
   fees or subsidies), paired with a buyer-symmetric Stage-2 visit strategy `θ` and an anonymous
   ex-post `n`-player allocation rule `Q` on `({0} ∪ [a, 1])^n` satisfying ex-post single-unit
   feasibility `∑ i, Q v i ≤ 1`.
2. `lem_redform_border` (**Lemma R5.1(i)**): Derives Border's inequality
   `∫ u in t..1, x₁_eq u * (θ₀ u * f u) ≤ (1 - F₁(t)^n) / n` for all `t ∈ [M.a, 1]` directly from
   ex-post single-unit feasibility `∑ i, Q v i ≤ 1` under the `n`-fold product measure `μ₁^n`.
3. `lem_redform_surplus` (**Lemma R5.1(ii)**): Shows `s₁(v) := ⨆ m, (v * xHat m - pHat m)` is
   convex, nondecreasing, and `1`-Lipschitz, and admits a globally nondecreasing selection
   `x₁ : ℝ → ℝ` in `[0, 1]` agreeing `dF₁`-a.e. with `x₁_eq`, with `s₁(v) = s₁(a) + ∫_a^v x₁` and
   `R₁ = n ∫_a^1 (v x₁(v) - s₁(v)) θ₀(v) f(v) dv`.
4. `lem_redform_rival_symm_and_initial` (**Lemma R5.1(iii)**): Establishes rival symmetry
   `F_j = F_riv` on `[ρ, 1]` and that strict preference `σ > 0` occurs on at most a single initial
   interval `[a, v_hat)`.
5. `lem_redform_above_vhat` (**Lemma R5.1(iv)**): Proves `x₁(v) = F_riv(v)^(n - 1)` for `dF₁`-a.e.
   `v ∈ [v_hat, 1]` even when `x₁` is discontinuous, using countability of isolated points of
   `{σ = 0}` and of non-differentiability points of the convex function `s₁`.
6. `lem_redform`: Bundled statement of Lemma R5.1(i)–(iv).
7. `end_to_end_remark1_bic` (**End-to-End Remark 1**): Under `0 < M.a`, `MonotoneOn M.psi [a, 1]`,
   and `0 ≤ M.psi M.a`, every `AnonymousBICMech M` in any Stage-2 SR continuation against
   `SPA(ρ*)^{m-1}` earns at most `sellerRev M (SPA M.rhoStar ...) (uniformVisit M) 0`.
-/

open MeasureTheory Set Filter Topology
open scoped Classical

namespace AuctionCompetition

/-! ### Part 1: Effective Type Measure, Product Measure, and `AnonymousBICMech` -/

section ProductMeasureAndBorder

variable (M : Market)

/-- Clamped extension of `M.f` agreeing with `M.f` on `[M.a, 1]` and continuous on all of `ℝ`. -/
private noncomputable def bicFExt (v : ℝ) : ℝ :=
  M.f (max M.a (min 1 v))

private lemma bicFExt_continuous : Continuous (bicFExt M) :=
  M.hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _, max_le M.ha1.le (min_le_left _ _)⟩)

private lemma bicFExt_eq {v : ℝ} (hv : v ∈ Icc M.a 1) : bicFExt M v = M.f v := by
  simp only [bicFExt, min_eq_right hv.2, max_eq_right hv.1]

/-- Measurable visitor density `ENNReal.ofReal (θ₀(v) * f(v))` supported on `[M.a, 1]`. -/
noncomputable def bicDensity (θ : VisitStrategy M) (v : ℝ) : ENNReal :=
  Set.indicator (Icc M.a 1) (fun u => ENNReal.ofReal (θ.θ 0 u * bicFExt M u)) v

private lemma bicDensity_measurable (θ : VisitStrategy M) : Measurable (bicDensity M θ) :=
  (ENNReal.measurable_ofReal.comp ((θ.hmeas 0).mul (bicFExt_continuous M).measurable)).indicator
    measurableSet_Icc

/-- Effective type distribution `μ₁` facing seller `0` on `{0} ∪ [M.a, 1]`:
an atom of mass `F₁(a)` at the phantom non-visitor type `0`, plus the continuous density
`θ₀(v) * f(v)` on `[M.a, 1]`. -/
noncomputable def bicEffMeasure (θ : VisitStrategy M) : Measure ℝ :=
  ENNReal.ofReal (effDist M θ 0 M.a) • Measure.dirac (0 : ℝ) +
    (volume.restrict (Icc M.a 1)).withDensity (bicDensity M θ)

/-- The `n`-fold i.i.d. product measure `μ₁^n` on `(Fin M.n → ℝ)`. -/
noncomputable def bicProdMeasure (θ : VisitStrategy M) : Measure (Fin M.n → ℝ) :=
  Measure.pi (fun _ : Fin M.n => bicEffMeasure M θ)

/-- Canonical player index `0 : Fin M.n`. -/
def bicPlayer0 : Fin M.n := ⟨0, by have := M.hn; omega⟩

/-- Interim winning probability `x₁_eq(u)` induced by an anonymous `n`-player ex-post allocation
rule `Q` on `({0} ∪ [a, 1])^n` under the i.i.d. effective type distribution `μ₁`. -/
noncomputable def bicInterimAlloc (θ : VisitStrategy M)
    (Q : (Fin M.n → ℝ) → Fin M.n → ℝ) (u : ℝ) : ℝ :=
  (∫⁻ v : Fin M.n → ℝ,
    ENNReal.ofReal (Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M))
    ∂(bicProdMeasure M θ)).toReal

lemma bicEffMeasure_apply_Iio (θ : VisitStrategy M) (ha : 0 < M.a) {t : ℝ} (ht : t ∈ Icc M.a 1) :
    bicEffMeasure M θ (Iio t) = ENNReal.ofReal (effDist M θ 0 t) := by
  unfold bicEffMeasure
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' (0 : ℝ) measurableSet_Iio,
    Set.indicator_of_mem (show (0 : ℝ) ∈ Iio t from lt_of_lt_of_le ha ht.1),
    Pi.one_apply, mul_one, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hinter : Iio t ∩ Icc M.a 1 = Ico M.a t := by
    ext u; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans ht.2⟩⟩
  rw [hinter]
  have hcongr : ∫⁻ u in Ico M.a t, bicDensity M θ u ∂volume =
      ∫⁻ u in Ico M.a t, ENNReal.ofReal (θ.θ 0 u * M.f u) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ico (fun u hu => ?_)
    have hu_icc : u ∈ Icc M.a 1 := ⟨hu.1, hu.2.le.trans ht.2⟩
    simp only [bicDensity, Set.indicator_of_mem hu_icc, bicFExt_eq M hu_icc]
  rw [hcongr]
  have hint_on : IntegrableOn (fun u => θ.θ 0 u * M.f u) (Ico M.a t) volume :=
    (visit_mul_f_integrableOn M θ 0).mono_set (fun u hu => ⟨hu.1, hu.2.le.trans ht.2⟩)
  have hnn : 0 ≤ᵐ[volume.restrict (Ico M.a t)] (fun u => θ.θ 0 u * M.f u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    exact mul_nonneg (θ.hnonneg 0 u) (M.f_nonneg_Iic (hu.2.le.trans ht.2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  have hsub := effDist_sub θ 0 M.ha1.le ht.2
  have hF1a_nn : 0 ≤ effDist M θ 0 M.a := effDist_nonneg θ 0 M.ha1.le
  have hdiff_nn : 0 ≤ ∫ u in M.a..t, θ.θ 0 u * M.f u :=
    intervalIntegral.integral_nonneg ht.1 (fun u hu => mul_nonneg (θ.hnonneg 0 u) (M.f_nonneg_Iic (hu.2.trans ht.2)))
  rw [← ENNReal.ofReal_add hF1a_nn hdiff_nn]
  congr 1; linarith

lemma bicEffMeasure_isProbabilityMeasure (θ : VisitStrategy M) :
    IsProbabilityMeasure (bicEffMeasure M θ) := by
  refine ⟨?_⟩
  unfold bicEffMeasure
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcongr : ∫⁻ u in Icc M.a 1, bicDensity M θ u ∂volume =
      ∫⁻ u in Icc M.a 1, ENNReal.ofReal (θ.θ 0 u * M.f u) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    simp only [bicDensity, Set.indicator_of_mem hu, bicFExt_eq M hu]
  rw [hcongr]
  have hint_on : IntegrableOn (fun u => θ.θ 0 u * M.f u) (Icc M.a 1) volume :=
    visit_mul_f_integrableOn M θ 0
  have hnn : 0 ≤ᵐ[volume.restrict (Icc M.a 1)] (fun u => θ.θ 0 u * M.f u) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact mul_nonneg (θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le M.ha1.le]
  have hF1a_nn : 0 ≤ effDist M θ 0 M.a := effDist_nonneg θ 0 M.ha1.le
  have hint_nn : 0 ≤ ∫ u in M.a..1, θ.θ 0 u * M.f u :=
    intervalIntegral.integral_nonneg M.ha1.le (fun u hu => mul_nonneg (θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2))
  rw [← ENNReal.ofReal_add hF1a_nn hint_nn]
  have hsum : effDist M θ 0 M.a + ∫ u in M.a..1, θ.θ 0 u * M.f u = 1 := by
    unfold effDist; ring
  rw [hsum, ENNReal.ofReal_one]

/-- Measurability of updating a single coordinate in `(Fin n → ℝ)`. -/
private lemma measurable_update_pi {α : Type*} [MeasurableSpace α] {n : ℕ} (i : Fin n)
    {f : α → Fin n → ℝ} {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => Function.update (f x) i (g x)) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j = i
  · subst hj; simpa only [Function.update_self] using hg
  · have heq : (fun x => Function.update (f x) i (g x) j) = fun x => f x j :=
      funext fun x => Function.update_of_ne hj _ _
    rw [heq]; exact (measurable_pi_apply j).comp hf

/-- Marginalizing coordinate `i` out of an i.i.d. product probability measure via `Function.update`. -/
private lemma lintegral_pi_eq_update {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (i : Fin n) {g : (Fin n → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ v : Fin n → ℝ, g v ∂(Measure.pi (fun _ : Fin n => μ)) =
      ∫⁻ u : ℝ, (∫⁻ v : Fin n → ℝ, g (Function.update v i u) ∂(Measure.pi (fun _ : Fin n => μ))) ∂μ := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
    let ν := Measure.pi (fun _ : Fin (k + 1) => μ)
    let ν' := Measure.pi (fun _ : Fin k => μ)
    have hmp : MeasurePreserving e ν (μ.prod ν') :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) i
    have hmp_symm : MeasurePreserving e.symm (μ.prod ν') ν := hmp.symm e
    have hupd_eq : ∀ (a u : ℝ) (w : Fin k → ℝ),
        Function.update (e.symm (a, w)) i u = e.symm (u, w) := by
      intro a u w
      ext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        change u = Fin.insertNth (α := fun _ : Fin (k + 1) => ℝ) j u w j
        exact (Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) => ℝ) j u w).symm
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Function.update_of_ne hj]
        change Fin.insertNth (α := fun _ : Fin (k + 1) => ℝ) i a w (i.succAbove l) =
          Fin.insertNth (α := fun _ : Fin (k + 1) => ℝ) i u w (i.succAbove l)
        simp only [Fin.insertNth_apply_succAbove]
    have hLHS : ∫⁻ v, g v ∂ν = ∫⁻ u, (∫⁻ w, g (e.symm (u, w)) ∂ν') ∂μ := by
      rw [← hmp_symm.lintegral_comp hg]
      exact lintegral_prod (fun p => g (e.symm p)) (hg.comp e.symm.measurable).aemeasurable
    rw [hLHS]
    congr 1; ext u
    have hmeas_upd : Measurable (fun v : Fin (k + 1) → ℝ => g (Function.update v i u)) :=
      hg.comp (measurable_update_pi i measurable_id measurable_const)
    rw [← hmp_symm.lintegral_comp hmeas_upd]
    have hcongr : (fun p : ℝ × (Fin k → ℝ) => g (Function.update (e.symm p) i u)) =
        fun p => g (e.symm (u, p.2)) := by
      ext ⟨a, w⟩; exact congrArg g (hupd_eq a u w)
    rw [hcongr, lintegral_prod (fun p : ℝ × (Fin k → ℝ) => g (e.symm (u, p.2)))
      ((hg.comp e.symm.measurable).comp (measurable_const.prodMk measurable_snd)).aemeasurable]
    dsimp only
    rw [lintegral_const, measure_univ, mul_one]

/-- Finite sum of `lintegral`s for measurable functions. -/
private lemma bic_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ENNReal) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, lintegral_add_left hfa, ih hfs]

/-- **Arbitrary Anonymous Single-Unit BIC Mechanism (`AnonymousBICMech M`)**:
Represents an arbitrary anonymous single-unit mechanism `(Msg, xHat, pHat)` (allowing arbitrary
dependence on realized visitor count `k`, ex-post randomization, and arbitrary entry fees or
subsidies) paired with a buyer-symmetric Stage-2 visit strategy `θ` and an anonymous ex-post
`n`-player allocation rule `Q` on `({0} ∪ [a, 1])^n` satisfying single-unit feasibility
`∑ i, Q v i ≤ 1`. -/
structure AnonymousBICMech (M : Market) where
  /-- Arbitrary nonempty message space offered by seller `0`. -/
  Msg : Type
  hMsg : Nonempty Msg
  /-- Interim winning probability `x̂(m) ∈ [0, 1]` for each message `m ∈ Msg`. -/
  xHat : Msg → ℝ
  hxHat_mem : ∀ m, xHat m ∈ Icc (0 : ℝ) 1
  /-- Interim expected payment `p̂(m) ∈ ℝ` for each message `m ∈ Msg` (entry fees/subsidies allowed). -/
  pHat : Msg → ℝ
  /-- Finiteness of the supremum interim surplus at `M.a` (hence everywhere on `ℝ`). -/
  hsurp_bdd : BddAbove (Set.range fun m => M.a * xHat m - pHat m)
  /-- Buyer-symmetric Stage-2 visit strategy `θ : [a, 1] → Δ^m`. -/
  θ : VisitStrategy M
  /-- Anonymous ex-post `n`-player allocation rule on `({0} ∪ [a, 1])^n`
  (with non-visitors embedded at phantom type `0`). -/
  Q : (Fin M.n → ℝ) → Fin M.n → ℝ
  hQ_meas : ∀ i, Measurable (fun v => Q v i)
  hQ_nonneg : ∀ v i, 0 ≤ Q v i
  hQ_sum_le_one : ∀ v, ∑ i : Fin M.n, Q v i ≤ 1
  hQ_zero : ∀ v i, v i = 0 → Q v i = 0
  hQ_anon : ∀ (σ : Equiv.Perm (Fin M.n)) (v : Fin M.n → ℝ) (i : Fin M.n),
    Q (v ∘ σ) i = Q v (σ i)
  /-- Equilibrium Stage-3 expected payment for a visiting type `v`. -/
  p1_eq : ℝ → ℝ
  /-- Stage-3 BIC: mimicking type `v`'s equilibrium play gives type `u` at most `s₁(u)`. -/
  hBIC_ub : ∀ v ∈ Icc M.a 1, ∀ u ∈ Icc M.a 1,
    u * bicInterimAlloc M θ Q v - p1_eq v ≤ ⨆ m : Msg, (u * xHat m - pHat m)
  /-- Stage-3 optimality for active visitors: a.e. active visitor attains `s₁(v)`. -/
  hBIC_opt : ∀ᵐ v ∂(volume.restrict (Icc M.a 1)), 0 < θ.θ 0 v →
    v * bicInterimAlloc M θ Q v - p1_eq v = ⨆ m : Msg, (v * xHat m - pHat m)

end ProductMeasureAndBorder

namespace AnonymousBICMech

variable {M : Market} (B : AnonymousBICMech M)

/-- Interim buyer surplus at seller `0`: `s₁(v) := sup_{m ∈ Msg} (v x̂(m) - p̂(m))`. -/
noncomputable def s1 (v : ℝ) : ℝ :=
  ⨆ m : B.Msg, (v * B.xHat m - B.pHat m)

/-- Equilibrium interim winning probability `x₁_eq(u)` at seller `0` induced by `Q`. -/
noncomputable def x1_eq (u : ℝ) : ℝ :=
  bicInterimAlloc M B.θ B.Q u

/-- Globally nondecreasing right-derivative selection `x₁(v) := s₁⁺(v)` on `ℝ`. -/
noncomputable def x1 (v : ℝ) : ℝ :=
  sInf ((fun h : ℝ => (B.s1 (v + h) - B.s1 v) / h) '' Ioi 0)

/-- Seller `0`'s expected revenue under the arbitrary BIC mechanism `B`:
`R₁ = n ∫_a^1 p₁_eq(v) θ₀(v) f(v) dv`. -/
noncomputable def sellerRev : ℝ :=
  (M.n : ℝ) * ∫ v in M.a..1, B.p1_eq v * B.θ.θ 0 v * M.f v

/-- Stage-2 sequential rationality (`IsSR_BIC`) when seller `0` posts `B` and all rivals `j ≠ 0`
post `SPA(ρ)`. -/
def IsSR_BIC (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Prop :=
  ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
    (0 < B.θ.θ 0 v → ∀ k : Fin M.m, k ≠ 0 →
      surplus M (SPA ρ hρ0 hρ1) (effDist M B.θ k) v ≤ B.s1 v) ∧
    (∀ j : Fin M.m, j ≠ 0 → 0 < B.θ.θ j v →
      B.s1 v ≤ surplus M (SPA ρ hρ0 hρ1) (effDist M B.θ j) v ∧
      ∀ k : Fin M.m, k ≠ 0 →
        surplus M (SPA ρ hρ0 hρ1) (effDist M B.θ k) v ≤
          surplus M (SPA ρ hρ0 hρ1) (effDist M B.θ j) v)

/-- Surplus gap `σ(v) := s₁(v) - s_riv(v)` against rivals at `SPA(ρ)`. -/
noncomputable def sigma (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (v : ℝ) : ℝ :=
  B.s1 v - srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) v

lemma x1_eq_mem_Icc (u : ℝ) : B.x1_eq u ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (bicEffMeasure M B.θ) := bicEffMeasure_isProbabilityMeasure M B.θ
  have : IsProbabilityMeasure (bicProdMeasure M B.θ) := by
    unfold bicProdMeasure; infer_instance
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold x1_eq bicInterimAlloc
  have hle : ∫⁻ v : Fin M.n → ℝ,
      ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M))
      ∂(bicProdMeasure M B.θ) ≤ 1 := by
    calc ∫⁻ v, ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M))
            ∂(bicProdMeasure M B.θ)
        ≤ ∫⁻ _v, (1 : ENNReal) ∂(bicProdMeasure M B.θ) := by
          refine lintegral_mono (fun v => ?_)
          have h1 : B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M) ≤ 1 := by
            calc B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M)
                ≤ ∑ i : Fin M.n, B.Q (Function.update v (bicPlayer0 M) u) i :=
                  Finset.single_le_sum (fun i _ => B.hQ_nonneg _ i) (Finset.mem_univ _)
              _ ≤ 1 := B.hQ_sum_le_one _
          exact ENNReal.ofReal_le_one.mpr h1
      _ = 1 := by simp
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

lemma x1_eq_measurable : Measurable B.x1_eq := by
  have : IsProbabilityMeasure (bicEffMeasure M B.θ) := bicEffMeasure_isProbabilityMeasure M B.θ
  have : IsProbabilityMeasure (bicProdMeasure M B.θ) := by
    unfold bicProdMeasure; infer_instance
  unfold x1_eq bicInterimAlloc
  refine ENNReal.measurable_toReal.comp ?_
  have hprod_meas : Measurable (fun p : ℝ × (Fin M.n → ℝ) =>
      ENNReal.ofReal (B.Q (Function.update p.2 (bicPlayer0 M) p.1) (bicPlayer0 M))) :=
    ENNReal.measurable_ofReal.comp ((B.hQ_meas (bicPlayer0 M)).comp
      (measurable_update_pi (bicPlayer0 M) measurable_snd measurable_fst))
  exact hprod_meas.lintegral_prod_right'

/-- **Lemma R5.1(i) (Border's Inequality from Ex-Post Single-Unit Feasibility)**:
Integrating the pointwise single-unit bound `∑_i Q_i(v) 1_{v_i ≥ t} ≤ 1_{max_i v_i ≥ t}` under
`μ₁^n` yields `∫ u in t..1, x₁_eq u * (θ₀ u * f u) ≤ (1 - F₁(t)^n) / n` for all `t ∈ [M.a, 1]`. -/
theorem lem_redform_border (ha : 0 < M.a) {t : ℝ} (ht : t ∈ Icc M.a 1) :
    ∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u) ≤
      (1 - (effDist M B.θ 0 t) ^ M.n) / (M.n : ℝ) := by
  have : IsProbabilityMeasure (bicEffMeasure M B.θ) := bicEffMeasure_isProbabilityMeasure M B.θ
  have : IsProbabilityMeasure (bicProdMeasure M B.θ) := by
    unfold bicProdMeasure; infer_instance
  let μ₁ := bicEffMeasure M B.θ
  let μn := bicProdMeasure M B.θ
  -- Step 1: By anonymity, every player `i` has the same conditional expected allocation `x₁_eq u`
  have hanon_int : ∀ (i : Fin M.n) (u : ℝ),
      ∫⁻ v, ENNReal.ofReal (B.Q (Function.update v i u) i) ∂μn =
        ENNReal.ofReal (B.x1_eq u) := by
    intro i u
    let σ : Equiv.Perm (Fin M.n) := Equiv.swap i (bicPlayer0 M)
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin M.n => ℝ) σ) μn μn :=
      measurePreserving_piCongrLeft (fun _ : Fin M.n => μ₁) σ
    have hsymm := hmp.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin M.n => ℝ) σ)
    have hupd_swap : ∀ v : Fin M.n → ℝ,
        B.Q (Function.update v i u) i =
          B.Q (Function.update (v ∘ σ) (bicPlayer0 M) u) (bicPlayer0 M) := by
      intro v
      have h1 := B.hQ_anon σ (Function.update v i u) (bicPlayer0 M)
      have hσ0 : σ (bicPlayer0 M) = i := Equiv.swap_apply_right i (bicPlayer0 M)
      rw [hσ0] at h1
      rw [← h1]
      congr 1
      ext j
      simp only [Function.comp_apply, Function.update]
      by_cases hj : j = bicPlayer0 M
      · subst hj; simp [hσ0]
      · have hσj : σ j ≠ i := by
          intro heq
          have : σ (σ j) = σ i := congrArg σ heq
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
          exact hj this
        simp [hj, hσj]
    have hmeas0 : Measurable (fun v : Fin M.n → ℝ =>
        ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M))) :=
      ENNReal.measurable_ofReal.comp ((B.hQ_meas (bicPlayer0 M)).comp
        (measurable_update_pi (bicPlayer0 M) measurable_id measurable_const))
    have hcomp_eq : (fun v : Fin M.n → ℝ => ENNReal.ofReal (B.Q (Function.update v i u) i)) =
        fun v => ENNReal.ofReal (B.Q (Function.update ((MeasurableEquiv.piCongrLeft
          (fun _ : Fin M.n => ℝ) σ).symm v) (bicPlayer0 M) u) (bicPlayer0 M)) := by
      ext v
      have hpeq : ((MeasurableEquiv.piCongrLeft (fun _ : Fin M.n => ℝ) σ).symm v) = v ∘ σ := by
        ext j
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hpeq, hupd_swap v]
    rw [hcomp_eq, hsymm.lintegral_comp hmeas0]
    have hfin : ∫⁻ v, ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M)) ∂μn ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∫⁻ v, ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M)) ∂μn
          ≤ ∫⁻ _v, (1 : ENNReal) ∂μn := lintegral_mono (fun v => ENNReal.ofReal_le_one.mpr
            ((Finset.single_le_sum (fun j _ => B.hQ_nonneg _ j) (Finset.mem_univ _)).trans
              (B.hQ_sum_le_one _)))
        _ = 1 := by simp
    exact (ENNReal.ofReal_toReal hfin).symm
  -- Step 2: Evaluate each player's upper-tail integral `∫⁻ v, (if t ≤ v i then Q v i else 0) ∂μn`
  have hplayer_int : ∀ i : Fin M.n,
      ∫⁻ v, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ∂μn =
        ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u)) := by
    intro i
    have hmeas_g : Measurable (fun v : Fin M.n → ℝ =>
        if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) :=
      Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply i))
        (ENNReal.measurable_ofReal.comp (B.hQ_meas i)) measurable_const
    dsimp only [μn]; unfold bicProdMeasure
    rw [lintegral_pi_eq_update i hmeas_g]
    have hinner : (fun u : ℝ => ∫⁻ v : Fin M.n → ℝ,
        (if t ≤ (Function.update v i u) i then ENNReal.ofReal (B.Q (Function.update v i u) i) else 0)
        ∂(Measure.pi fun _ : Fin M.n => bicEffMeasure M B.θ)) =
        fun u => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0 := by
      ext u
      simp only [Function.update_self]
      by_cases htu : t ≤ u
      · simp only [htu, ↓reduceIte]; exact hanon_int i u
      · simp [htu]
    rw [hinner]
    unfold bicEffMeasure
    rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    have hmeas_ind : Measurable (fun u : ℝ => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0) :=
      Measurable.ite measurableSet_Ici (ENNReal.measurable_ofReal.comp B.x1_eq_measurable)
        measurable_const
    rw [lintegral_dirac' (0 : ℝ) hmeas_ind,
      ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (lt_of_lt_of_le ha ht.1))),
      mul_zero, zero_add,
      lintegral_withDensity_eq_lintegral_mul _ (bicDensity_measurable M B.θ) hmeas_ind]
    have hcongr : ∫⁻ u in Icc M.a 1,
        (bicDensity M B.θ * fun u => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0) u ∂volume =
        ∫⁻ u in Icc t 1, ENNReal.ofReal (B.x1_eq u * (B.θ.θ 0 u * M.f u)) ∂volume := by
      have h1 : ∀ u ∈ Icc M.a 1,
          (bicDensity M B.θ * fun u => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0) u =
            (Icc t 1).indicator (fun u => ENNReal.ofReal (B.x1_eq u * (B.θ.θ 0 u * M.f u))) u := by
        intro u hu
        simp only [Pi.mul_apply, bicDensity, Set.indicator_of_mem hu, bicFExt_eq M hu]
        by_cases htu : t ≤ u
        · simp only [htu, ↓reduceIte]
          rw [Set.indicator_of_mem (show u ∈ Icc t 1 from ⟨htu, hu.2⟩),
            ← ENNReal.ofReal_mul (mul_nonneg (B.θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2)), mul_comm]
        · simp only [htu, ↓reduceIte, mul_zero]
          rw [Set.indicator_of_notMem (show u ∉ Icc t 1 from fun h => htu h.1)]
      rw [setLIntegral_congr_fun measurableSet_Icc h1,
        lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc_left ht.1)]
    rw [hcongr]
    have hint_on : IntegrableOn (fun u => B.x1_eq u * (B.θ.θ 0 u * M.f u)) (Icc t 1) volume := by
      have hw := (visit_mul_f_integrableOn M B.θ 0).mono_set (Icc_subset_Icc_left ht.1)
      refine hw.mono' (B.x1_eq_measurable.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hx := B.x1_eq_mem_Icc u
      have hwnn : 0 ≤ B.θ.θ 0 u * M.f u := mul_nonneg (B.θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hwnn)]
      nlinarith [hx.2]
    have hnn : 0 ≤ᵐ[volume.restrict (Icc t 1)] (fun u => B.x1_eq u * (B.θ.θ 0 u * M.f u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact mul_nonneg (B.x1_eq_mem_Icc u).1 (mul_nonneg (B.θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
  -- Step 3: Integrate the ex-post single-unit bound over `μn`
  let E : Set (Fin M.n → ℝ) := {v | ∃ i : Fin M.n, t ≤ v i}
  have hEc : Eᶜ = Set.univ.pi (fun _ : Fin M.n => Iio t) := by
    ext v; simp [E, Set.mem_pi]
  have hEc_meas : MeasurableSet Eᶜ := by
    rw [hEc]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Iio)
  have hE_meas : MeasurableSet E := hEc_meas.of_compl
  have hpt : ∀ v : Fin M.n → ℝ,
      ∑ i : Fin M.n, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ≤
        E.indicator (1 : (Fin M.n → ℝ) → ENNReal) v := by
    intro v
    by_cases hv : v ∈ E
    · rw [Set.indicator_of_mem hv, Pi.one_apply]
      have hsum_real : ∑ i : Fin M.n, (if t ≤ v i then B.Q v i else 0) ≤ 1 := by
        calc ∑ i : Fin M.n, (if t ≤ v i then B.Q v i else 0)
            ≤ ∑ i : Fin M.n, B.Q v i := Finset.sum_le_sum (fun i _ => by
              split_ifs
              · exact le_rfl
              · exact B.hQ_nonneg v i)
          _ ≤ 1 := B.hQ_sum_le_one v
      have heq_sum : ∑ i : Fin M.n, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) =
          ENNReal.ofReal (∑ i : Fin M.n, if t ≤ v i then B.Q v i else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs; exact B.hQ_nonneg v i; exact le_rfl)]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> simp
      rw [heq_sum]
      exact ENNReal.ofReal_le_one.mpr hsum_real
    · rw [Set.indicator_of_notMem hv]
      have h0 : ∀ i : Fin M.n, ¬ (t ≤ v i) := fun i hi => hv ⟨i, hi⟩
      simp [h0]
  have hmeas_term : ∀ i ∈ (Finset.univ : Finset (Fin M.n)),
      Measurable (fun v : Fin M.n → ℝ => if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) :=
    fun i _ => Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply i))
      (ENNReal.measurable_ofReal.comp (B.hQ_meas i)) measurable_const
  have hlin_le : (M.n : ENNReal) * ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u)) ≤
      μn E := by
    calc (M.n : ENNReal) * ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u))
        = ∑ _i : Fin M.n, ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin M.n, ∫⁻ v, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ∂μn :=
          Finset.sum_congr rfl (fun i _ => (hplayer_int i).symm)
      _ = ∫⁻ v, ∑ i : Fin M.n, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ∂μn :=
          (bic_lintegral_finset_sum Finset.univ _ hmeas_term).symm
      _ ≤ ∫⁻ v, E.indicator (1 : (Fin M.n → ℝ) → ENNReal) v ∂μn := lintegral_mono hpt
      _ = μn E := lintegral_indicator_one hE_meas
  -- Step 4: Evaluate `μn E = 1 - F₁(t)^n` and convert to `ℝ`
  have hμn_Ec : μn Eᶜ = ENNReal.ofReal ((effDist M B.θ 0 t) ^ M.n) := by
    rw [hEc]
    unfold μn bicProdMeasure
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [bicEffMeasure_apply_Iio M B.θ ha ht, ENNReal.ofReal_pow (effDist_nonneg B.θ 0 ht.2)]
  have hμn_E : μn E = ENNReal.ofReal (1 - (effDist M B.θ 0 t) ^ M.n) := by
    have hcompl := prob_compl_eq_one_sub (μ := μn) hEc_meas
    rw [compl_compl] at hcompl
    rw [hcompl, hμn_Ec, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub 1 (pow_nonneg (effDist_nonneg B.θ 0 ht.2) _)]
  rw [hμn_E] at hlin_le
  have hnat_eq : (M.n : ENNReal) = ENNReal.ofReal (M.n : ℝ) := by simp
  rw [hnat_eq, ← ENNReal.ofReal_mul (Nat.cast_nonneg M.n)] at hlin_le
  have hpow_le1 : (effDist M B.θ 0 t) ^ M.n ≤ 1 :=
    pow_le_one₀ (effDist_nonneg B.θ 0 ht.2) (effDist_le_one B.θ 0 ht.2)
  have hreal : (M.n : ℝ) * ∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u) ≤
      1 - (effDist M B.θ 0 t) ^ M.n :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hpow_le1)).mp hlin_le
  exact (le_div_iff₀ M.n_pos_real).mpr (by linarith)

/-! ### Part 2: Convexity, 1-Lipschitzness, and Selection — Lemma R5.1(ii) -/

lemma bddAbove_surp (v : ℝ) : BddAbove (Set.range fun m : B.Msg => v * B.xHat m - B.pHat m) := by
  obtain ⟨C, hC⟩ := B.hsurp_bdd
  refine ⟨C + |v - M.a|, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hma : M.a * B.xHat m - B.pHat m ≤ C := hC ⟨m, rfl⟩
  have hxm := B.hxHat_mem m
  have hdiff : (v - M.a) * B.xHat m ≤ |v - M.a| := by
    calc (v - M.a) * B.xHat m ≤ |v - M.a| * B.xHat m :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hxm.1
      _ ≤ |v - M.a| * 1 := mul_le_mul_of_nonneg_left hxm.2 (abs_nonneg _)
      _ = |v - M.a| := mul_one _
  linarith

lemma s1_mono : Monotone B.s1 := by
  intro u v huv
  have : Nonempty B.Msg := B.hMsg
  exact ciSup_mono (B.bddAbove_surp v) (fun m => by
    have hxm := (B.hxHat_mem m).1
    nlinarith)

lemma s1_sub_le (u v : ℝ) (huv : u ≤ v) : B.s1 v - B.s1 u ≤ v - u := by
  have : Nonempty B.Msg := B.hMsg
  have hle : B.s1 v ≤ B.s1 u + (v - u) := by
    unfold s1
    refine ciSup_le (fun m => ?_)
    have hm_le : u * B.xHat m - B.pHat m ≤ ⨆ k : B.Msg, (u * B.xHat k - B.pHat k) :=
      le_ciSup (B.bddAbove_surp u) m
    have hxm := (B.hxHat_mem m).2
    nlinarith
  linarith

lemma s1_lipschitz : LipschitzWith 1 B.s1 := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (B.s1_mono huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith [B.s1_sub_le u v huv]
  · rw [abs_of_nonneg (sub_nonneg.mpr (B.s1_mono hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact B.s1_sub_le v u hvu

lemma s1_continuous : Continuous B.s1 := B.s1_lipschitz.continuous

lemma s1_convex : ConvexOn ℝ Set.univ B.s1 := by
  have : Nonempty B.Msg := B.hMsg
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold s1
  refine ciSup_le (fun m => ?_)
  have hx : x * B.xHat m - B.pHat m ≤ ⨆ k : B.Msg, (x * B.xHat k - B.pHat k) :=
    le_ciSup (B.bddAbove_surp x) m
  have hy : y * B.xHat m - B.pHat m ≤ ⨆ k : B.Msg, (y * B.xHat k - B.pHat k) :=
    le_ciSup (B.bddAbove_surp y) m
  have hlin : (a • x + b • y) * B.xHat m - B.pHat m =
      a * (x * B.xHat m - B.pHat m) + b * (y * B.xHat m - B.pHat m) := by
    simp only [smul_eq_mul]
    calc (a * x + b * y) * B.xHat m - B.pHat m
        = (a * x + b * y) * B.xHat m - (a + b) * B.pHat m := by rw [hab, one_mul]
      _ = a * (x * B.xHat m - B.pHat m) + b * (y * B.xHat m - B.pHat m) := by ring
  rw [hlin]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma s1_secant_mem_Icc (v : ℝ) {h : ℝ} (hh : 0 < h) :
    (B.s1 (v + h) - B.s1 v) / h ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (B.s1_mono (by linarith))) hh.le
  · exact (div_le_one hh).mpr (by simpa using B.s1_sub_le v (v + h) (by linarith))

private lemma s1_secant_mono_h (v : ℝ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    (B.s1 (v + h₁) - B.s1 v) / h₁ ≤ (B.s1 (v + h₂) - B.s1 v) / h₂ := by
  have h := B.s1_convex.secant_mono (Set.mem_univ v) (Set.mem_univ (v + h₁))
    (Set.mem_univ (v + h₂)) (by linarith) (by linarith) (by linarith)
  simpa only [add_sub_cancel_left] using h

lemma x1_mem_Icc (v : ℝ) : B.x1 v ∈ Icc (0 : ℝ) 1 := by
  let S : Set ℝ := (fun h : ℝ => (B.s1 (v + h) - B.s1 v) / h) '' Ioi 0
  have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have hSne : S.Nonempty := ⟨(B.s1 (v + 1) - B.s1 v) / 1, 1, h1_mem, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨h, hh, rfl⟩; exact (B.s1_secant_mem_Icc v hh).1⟩
  refine ⟨le_csInf hSne (fun y hy => ?_),
    (csInf_le hS_bdd ⟨1, h1_mem, rfl⟩).trans (B.s1_secant_mem_Icc v zero_lt_one).2⟩
  rcases hy with ⟨h, hh, rfl⟩
  exact (B.s1_secant_mem_Icc v hh).1

lemma x1_le_secant (v : ℝ) {h : ℝ} (hh : 0 < h) :
    B.x1 v ≤ (B.s1 (v + h) - B.s1 v) / h := by
  have hS_bdd : BddBelow ((fun h : ℝ => (B.s1 (v + h) - B.s1 v) / h) '' Ioi 0) :=
    ⟨0, by rintro _ ⟨k, hk, rfl⟩; exact (B.s1_secant_mem_Icc v hk).1⟩
  exact csInf_le hS_bdd ⟨h, hh, rfl⟩

lemma x1_mono : Monotone B.x1 := by
  intro u v huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
    refine le_csInf ⟨(B.s1 (v + 1) - B.s1 v) / 1, 1, h1_mem, rfl⟩ ?_
    rintro _ ⟨h, hh, rfl⟩
    have h1 : B.x1 u ≤ (B.s1 v - B.s1 u) / (v - u) := by
      have := B.x1_le_secant u (sub_pos.mpr hlt)
      rwa [add_sub_cancel] at this
    have h2 : (B.s1 v - B.s1 u) / (v - u) ≤ (B.s1 (v + h) - B.s1 v) / h := by
      have hh_pos : 0 < h := hh
      have hc := B.s1_convex.secant_mono (Set.mem_univ v) (Set.mem_univ u)
        (Set.mem_univ (v + h)) (ne_of_lt hlt) (by linarith) (by linarith)
      have hrew1 : (B.s1 u - B.s1 v) / (u - v) = (B.s1 v - B.s1 u) / (v - u) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      have hrew2 : v + h - v = h := by ring
      rwa [hrew1, hrew2] at hc
    exact h1.trans h2

lemma s1_hasDerivWithinAt_Ioi (v : ℝ) : HasDerivWithinAt B.s1 (B.x1 v) (Ioi v) v := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let S : Set ℝ := (fun h : ℝ => (B.s1 (v + h) - B.s1 v) / h) '' Ioi 0
  have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have hSne : S.Nonempty := ⟨(B.s1 (v + 1) - B.s1 v) / 1, 1, h1_mem, rfl⟩
  obtain ⟨_, ⟨δ, hδ_pos, rfl⟩, hδ_lt⟩ := Real.lt_sInf_add_pos hSne hε
  refine ⟨δ, hδ_pos, fun u hu hdist => ?_⟩
  rw [Set.mem_sdiff, mem_Ioi] at hu
  have hsub_pos : 0 < u - v := sub_pos.mpr hu.1
  have hsub_lt : u - v < δ := by
    rw [Real.dist_eq, abs_of_pos hsub_pos] at hdist; exact hdist
  have hslope_eq : slope B.s1 v u = (B.s1 (v + (u - v)) - B.s1 v) / (u - v) := by
    rw [slope_def_field, add_sub_cancel]
  rw [Real.dist_eq, hslope_eq]
  have hge : B.x1 v ≤ (B.s1 (v + (u - v)) - B.s1 v) / (u - v) := B.x1_le_secant v hsub_pos
  have hle : (B.s1 (v + (u - v)) - B.s1 v) / (u - v) ≤ (B.s1 (v + δ) - B.s1 v) / δ :=
    B.s1_secant_mono_h v hsub_pos hsub_lt.le
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have hδ_lt' : (B.s1 (v + δ) - B.s1 v) / δ < B.x1 v + ε := hδ_lt
  linarith

lemma s1_eq_integral_x1 (a b : ℝ) : B.s1 b - B.s1 a = ∫ u in a..b, B.x1 u := by
  have hint : IntervalIntegrable B.x1 volume a b :=
    (B.x1_mono.monotoneOn (uIcc a b)).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right B.s1_continuous.continuousOn
    (fun x _ => B.s1_hasDerivWithinAt_Ioi x) hint).symm

lemma s1_hasDerivAt_of_continuousAt_x1 {v : ℝ} (hc : ContinuousAt B.x1 v) :
    HasDerivAt B.s1 (B.x1 v) v := by
  have heq : B.s1 = fun w => B.s1 0 + ∫ u in (0 : ℝ)..w, B.x1 u := by
    ext w; linarith [B.s1_eq_integral_x1 0 w]
  rw [heq]
  have hint : IntervalIntegrable B.x1 volume 0 v :=
    (B.x1_mono.monotoneOn (uIcc 0 v)).intervalIntegrable
  have h1 : HasDerivAt (fun w => ∫ u in (0 : ℝ)..w, B.x1 u) (B.x1 v) v :=
    intervalIntegral.integral_hasDerivAt_right hint
      B.x1_mono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc
  exact h1.const_add (B.s1 0)

lemma countable_not_hasDerivAt_s1 : {v : ℝ | ¬ HasDerivAt B.s1 (B.x1 v) v}.Countable :=
  B.x1_mono.countable_not_continuousAt.mono
    (show {v : ℝ | ¬ HasDerivAt B.s1 (B.x1 v) v} ⊆ {v : ℝ | ¬ ContinuousAt B.x1 v} from
      fun _ hv hc => hv (B.s1_hasDerivAt_of_continuousAt_x1 hc))

/-- **Lemma R5.1(ii) (Convex Envelope, Globally Nondecreasing Selection, and Revenue Identity)**:
`s₁` is convex, nondecreasing, and `1`-Lipschitz; the right-derivative selection `x₁` is globally
nondecreasing in `[0, 1]`, agrees `dF₁`-a.e. with `x₁_eq`, satisfies `s₁(v) = s₁(a) + ∫_a^v x₁`,
satisfies Border's inequality, and represents seller `0`'s expected revenue as
`R₁ = n ∫_a^1 (v x₁(v) - s₁(v)) θ₀(v) f(v) dv`. -/
theorem lem_redform_surplus (ha : 0 < M.a) :
    ConvexOn ℝ Set.univ B.s1 ∧
    Monotone B.s1 ∧
    LipschitzWith 1 B.s1 ∧
    Monotone B.x1 ∧
    (∀ v, B.x1 v ∈ Icc (0 : ℝ) 1) ∧
    (∀ v ∈ Icc M.a 1, B.s1 v = B.s1 M.a + ∫ u in M.a..v, B.x1 u) ∧
    (∀ᵐ v ∂(volume.restrict (Icc M.a 1)), 0 < B.θ.θ 0 v → B.x1_eq v = B.x1 v) ∧
    (∀ t ∈ Icc M.a 1, ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) ≤ h_n M.n (1 - effDist M B.θ 0 t)) ∧
    B.sellerRev = (M.n : ℝ) * ∫ v in M.a..1, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v := by
  have hae_diff : ∀ᵐ v ∂volume, HasDerivAt B.s1 (B.x1 v) v := by
    filter_upwards [compl_mem_ae_iff.mpr (B.countable_not_hasDerivAt_s1.measure_zero volume)] with v hv
    exact of_not_not hv
  have hne_a : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
  have hne_1 : ∀ᵐ v ∂volume, v ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
  have hae_eq : ∀ᵐ v ∂(volume.restrict (Icc M.a 1)), 0 < B.θ.θ 0 v → B.x1_eq v = B.x1 v := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hopt := (ae_restrict_iff' measurableSet_Icc).mp B.hBIC_opt
    filter_upwards [hae_diff, hne_a, hne_1, hopt] with v hv_diff hva hv1 hv_opt hv_mem hpos
    have hv_oo : v ∈ Ioo M.a 1 := ⟨lt_of_le_of_ne hv_mem.1 (Ne.symm hva), lt_of_le_of_ne hv_mem.2 hv1⟩
    have hopt_v : v * B.x1_eq v - B.p1_eq v = B.s1 v := hv_opt hv_mem hpos
    have hsubg : ∀ u ∈ Icc M.a 1, (u - v) * B.x1_eq v ≤ B.s1 u - B.s1 v := by
      intro u hu
      have hub := B.hBIC_ub v hv_mem u hu
      change u * B.x1_eq v - B.p1_eq v ≤ B.s1 u at hub
      linarith
    have hle : B.x1_eq v ≤ B.x1 v := by
      have htend := (hasDerivAt_iff_tendsto_slope.mp hv_diff).mono_left
        (nhdsWithin_mono v (show Ioo v 1 ⊆ ({v}ᶜ : Set ℝ) from fun u hu => ne_of_gt hu.1))
      have : (𝓝[Ioo v 1] v).NeBot := left_nhdsWithin_Ioo_neBot hv_oo.2
      refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => ?_)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hu.1)]
      have hu_icc : u ∈ Icc M.a 1 := ⟨hv_mem.1.trans hu.1.le, hu.2.le⟩
      linarith [hsubg u hu_icc]
    have hge : B.x1 v ≤ B.x1_eq v := by
      have htend := (hasDerivAt_iff_tendsto_slope.mp hv_diff).mono_left
        (nhdsWithin_mono v (show Ioo M.a v ⊆ ({v}ᶜ : Set ℝ) from fun u hu => ne_of_lt hu.2))
      have : (𝓝[Ioo M.a v] v).NeBot := right_nhdsWithin_Ioo_neBot hv_oo.1
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => ?_)
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hu.2)]
      have hu_icc : u ∈ Icc M.a 1 := ⟨hu.1.le, hu.2.le.trans hv_mem.2⟩
      linarith [hsubg u hu_icc]
    exact le_antisymm hle hge
  have hborder_x1 : ∀ t ∈ Icc M.a 1,
      ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) ≤ h_n M.n (1 - effDist M B.θ 0 t) := by
    intro t ht
    have hcongr : ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) =
        ∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u) := by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      change ∀ᵐ u ∂(volume.restrict (Icc t 1)),
        B.x1 u * (B.θ.θ 0 u * M.f u) = B.x1_eq u * (B.θ.θ 0 u * M.f u)
      have hsub_ae := (ae_restrict_iff' measurableSet_Icc).mp hae_eq
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hsub_ae] with u hu hu_mem
      rcases eq_or_lt_of_le (B.θ.hnonneg 0 u) with h0 | hpos
      · simp [← h0]
      · rw [hu ⟨ht.1.trans hu_mem.1, hu_mem.2⟩ hpos]
    rw [hcongr]
    have hbd := B.lem_redform_border ha ht
    unfold h_n
    rwa [show 1 - (1 - effDist M B.θ 0 t) = effDist M B.θ 0 t by ring]
  have hrev_eq : B.sellerRev =
      (M.n : ℝ) * ∫ v in M.a..1, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v := by
    unfold sellerRev
    congr 1
    rw [intervalIntegral.integral_of_le M.ha1.le, intervalIntegral.integral_of_le M.ha1.le,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [B.hBIC_opt, hae_eq] with v hv_opt hv_eq
    rcases eq_or_lt_of_le (B.θ.hnonneg 0 v) with h0 | hpos
    · simp [← h0]
    · have h1 : v * B.x1_eq v - B.p1_eq v = B.s1 v := hv_opt hpos
      have h2 : B.x1_eq v = B.x1 v := hv_eq hpos
      rw [h2] at h1
      have hp : B.p1_eq v = v * B.x1 v - B.s1 v := by linarith
      rw [hp]
  refine ⟨B.s1_convex, B.s1_mono, B.s1_lipschitz, B.x1_mono, B.x1_mem_Icc,
    fun v _ => by linarith [B.s1_eq_integral_x1 M.a v], hae_eq, hborder_x1, hrev_eq⟩

/-! ### Part 3: Rival Symmetry and Single Initial `σ > 0` Interval — Lemma R5.1(iii) -/

/-- Rival symmetry under `IsSR_BIC`: all rivals `j ≠ 0` posting `SPA(ρ)` share the common
effective distribution `F_riv = FrivOf M (effDist M B.θ 0)` on `[ρ, 1]`. -/
theorem lem_redform_rival_symmetry {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSR : B.IsSR_BIC ρ hρ0 hρ1) :
    ∀ j : Fin M.m, j ≠ 0 → ∀ v ∈ Icc ρ 1,
      effDist M B.θ j v = FrivOf M (effDist M B.θ 0) v := by
  have hpair : ∀ j k : Fin M.m, j ≠ 0 → k ≠ 0 → ∀ v ∈ Icc ρ 1,
      effDist M B.θ j v = effDist M B.θ k v := by
    intro j k hj hk
    let Fj := effDist M B.θ j
    let Fk := effDist M B.θ k
    let sj := surplus M (SPA ρ hρ0 hρ1) Fj
    let sk := surplus M (SPA ρ hρ0 hρ1) Fk
    let H : ℝ → ℝ := fun v => Fj v - Fk v
    let S : ℝ → ℝ := fun v => sj v - sk v
    have hH_cont : ContinuousOn H (Icc ρ 1) :=
      ((effDist_continuousOn B.θ j).mono Icc_subset_Iic_self).sub
        ((effDist_continuousOn B.θ k).mono Icc_subset_Iic_self)
    have hS_cont : ContinuousOn S (Icc ρ 1) :=
      ((surplus_continuousOn M (SPA ρ hρ0 hρ1) Fj (vs_effDist_monotoneOn B.θ j)
        (fun x hx => effDist_nonneg B.θ j hx) (fun x hx => effDist_le_one B.θ j hx)).mono Icc_subset_Iic_self).sub
      ((surplus_continuousOn M (SPA ρ hρ0 hρ1) Fk (vs_effDist_monotoneOn B.θ k)
        (fun x hx => effDist_nonneg B.θ k hx) (fun x hx => effDist_le_one B.θ k hx)).mono Icc_subset_Iic_self)
    have hH_int : IntervalIntegrable (fun v => (B.θ.θ j v - B.θ.θ k v) * M.f v) volume ρ 1 := by
      have h1 := (B.θ.mul_f_intervalIntegrable j hρ1 le_rfl).sub
        (B.θ.mul_f_intervalIntegrable k hρ1 le_rfl)
      exact h1.congr (fun v _ => by ring)
    have hS_int : IntervalIntegrable (fun v => (Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1)) volume ρ 1 :=
      ((((effDist_continuousOn B.θ j).mono Icc_subset_Iic_self).pow (M.n - 1)).sub
        (((effDist_continuousOn B.θ k).mono Icc_subset_Iic_self).pow (M.n - 1))).intervalIntegrable_of_Icc hρ1
    have hH_eq : ∀ v ∈ Icc ρ 1, H v - H ρ = ∫ u in ρ..v, (B.θ.θ j u - B.θ.θ k u) * M.f u := by
      intro v hv
      have h1 := effDist_sub B.θ j hρ1 hv.2
      have h2 := effDist_sub B.θ k hρ1 hv.2
      have h3 := intervalIntegral.integral_sub (B.θ.mul_f_intervalIntegrable j hρ1 hv.2)
        (B.θ.mul_f_intervalIntegrable k hρ1 hv.2)
      have h4 : ∫ u in ρ..v, (B.θ.θ j u * M.f u - B.θ.θ k u * M.f u) =
          ∫ u in ρ..v, (B.θ.θ j u - B.θ.θ k u) * M.f u :=
        intervalIntegral.integral_congr (fun u _ => by ring)
      dsimp only [H, Fj, Fk]; linarith
    have hS_ρ : S ρ = 0 := by
      dsimp only [S, sj, sk]
      rw [surplus_zero_of_le_r M (SPA ρ hρ0 hρ1) Fj hρ0 le_rfl,
        surplus_zero_of_le_r M (SPA ρ hρ0 hρ1) Fk hρ0 le_rfl, sub_self]
    have hS_eq : ∀ v ∈ Icc ρ 1, S v - S ρ = ∫ u in ρ..v, ((Fj u) ^ (M.n - 1) - (Fk u) ^ (M.n - 1)) := by
      intro v hv
      rw [hS_ρ, sub_zero]
      have hsj_v := surplus_SPA_eq M ρ hρ0 hρ1 Fj (vs_effDist_monotoneOn B.θ j)
        (fun x hx => effDist_nonneg B.θ j hx) (hρ0.trans hv.1) hv.2
      have hsk_v := surplus_SPA_eq M ρ hρ0 hρ1 Fk (vs_effDist_monotoneOn B.θ k)
        (fun x hx => effDist_nonneg B.θ k hx) (hρ0.trans hv.1) hv.2
      rw [max_eq_left hv.1] at hsj_v hsk_v
      dsimp only [S, sj, sk]; rw [hsj_v, hsk_v]
      exact (intervalIntegral.integral_sub
        (((effDist_continuousOn B.θ j).mono (fun x (hx : x ∈ Icc ρ v) => hx.2.trans hv.2)).pow (M.n - 1)
          |>.intervalIntegrable_of_Icc hv.1)
        (((effDist_continuousOn B.θ k).mono (fun x (hx : x ∈ Icc ρ v) => hx.2.trans hv.2)).pow (M.n - 1)
          |>.intervalIntegrable_of_Icc hv.1)).symm
    have hibp := vs_indef_integral_mul_sub hρ1 hH_int hS_int hH_cont hS_cont hH_eq hS_eq
    have hH1 : H 1 = 0 := by simp only [H, Fj, Fk, vs_effDist_one, sub_self]
    rw [hH1, hS_ρ, zero_mul, mul_zero, sub_self] at hibp
    have hsplit_ibp :
        ∫ v in ρ..1, ((B.θ.θ j v - B.θ.θ k v) * M.f v * S v +
          H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) =
        (∫ v in ρ..1, S v * ((B.θ.θ j v - B.θ.θ k v) * M.f v)) +
        (∫ v in ρ..1, H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) := by
      have hi1 : IntervalIntegrable (fun v => (B.θ.θ j v - B.θ.θ k v) * M.f v * S v) volume ρ 1 :=
        hH_int.mul_continuousOn (by rw [uIcc_of_le hρ1]; exact hS_cont)
      have hi2 : IntervalIntegrable (fun v => H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) volume ρ 1 :=
        hS_int.continuousOn_mul (by rw [uIcc_of_le hρ1]; exact hH_cont)
      rw [intervalIntegral.integral_add hi1 hi2]
      congr 1
      exact intervalIntegral.integral_congr (fun v _ => by ring)
    have hibp' : (∫ v in ρ..1, S v * ((B.θ.θ j v - B.θ.θ k v) * M.f v)) +
        (∫ v in ρ..1, H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) = 0 := by linarith
    have hterm1_nn : 0 ≤ ∫ v in ρ..1, S v * ((B.θ.θ j v - B.θ.θ k v) * M.f v) := by
      rw [intervalIntegral.integral_of_le hρ1]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      have hSR_ae := (ae_restrict_iff' measurableSet_Icc).mp hSR
      filter_upwards [hSR_ae] with v hvSR hv_ioc
      by_cases hva : v < M.a
      · rw [M.hf_below v hva, mul_zero, mul_zero]
      · push Not at hva
        have hv_icc : v ∈ Icc M.a 1 := ⟨hva, hv_ioc.2⟩
        have hsr_v := hvSR hv_icc
        have hf_nn : 0 ≤ M.f v := M.f_nonneg_Iic hv_ioc.2
        have h1 : 0 ≤ S v * (B.θ.θ j v - B.θ.θ k v) := by
          rcases lt_trichotomy (sj v) (sk v) with hlt | heq | hgt
          · have hj0 : B.θ.θ j v = 0 := by
              by_contra hne
              have hle := (hsr_v.2 j hj (lt_of_le_of_ne (B.θ.hnonneg j v) (Ne.symm hne))).2 k hk
              linarith
            have hkn : 0 ≤ B.θ.θ k v := B.θ.hnonneg k v
            dsimp only [S]; rw [hj0]; nlinarith
          · dsimp only [S]; rw [heq, sub_self, zero_mul]
          · have hk0 : B.θ.θ k v = 0 := by
              by_contra hne
              have hle := (hsr_v.2 k hk (lt_of_le_of_ne (B.θ.hnonneg k v) (Ne.symm hne))).2 j hj
              linarith
            have hjn : 0 ≤ B.θ.θ j v := B.θ.hnonneg j v
            dsimp only [S]; rw [hk0]; nlinarith
        have : S v * ((B.θ.θ j v - B.θ.θ k v) * M.f v) = (S v * (B.θ.θ j v - B.θ.θ k v)) * M.f v := by ring
        rw [this]; exact mul_nonneg h1 hf_nn
    have hprod_nn : ∀ v ∈ Icc ρ 1, 0 ≤ H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1)) := by
      intro v hv
      have h1 : 0 ≤ Fj v := effDist_nonneg B.θ j hv.2
      have h2 : 0 ≤ Fk v := effDist_nonneg B.θ k hv.2
      dsimp only [H]
      rcases le_total (Fj v) (Fk v) with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (pow_le_pow_left₀ h1 hle (M.n - 1)))
      · exact mul_nonneg (sub_nonneg.mpr hle)
          (sub_nonneg.mpr (pow_le_pow_left₀ h2 hle (M.n - 1)))
    have hprod_cont : ContinuousOn (fun v => H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) (Icc ρ 1) :=
      hH_cont.mul ((((effDist_continuousOn B.θ j).mono Icc_subset_Iic_self).pow (M.n - 1)).sub
        (((effDist_continuousOn B.θ k).mono Icc_subset_Iic_self).pow (M.n - 1)))
    have hterm2_nn : 0 ≤ ∫ v in ρ..1, H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1)) :=
      intervalIntegral.integral_nonneg hρ1 hprod_nn
    have hterm2_zero : ∫ v in ρ..1, H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1)) = 0 := by linarith
    intro v hv
    by_contra hne
    have hpos_v : 0 < H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1)) := by
      have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
      have h1 : 0 ≤ Fj v := effDist_nonneg B.θ j hv.2
      have h2 : 0 ≤ Fk v := effDist_nonneg B.θ k hv.2
      dsimp only [H]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (pow_lt_pow_left₀ hlt h1 hn1))
      · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (pow_lt_pow_left₀ hgt h2 hn1))
    rcases eq_or_lt_of_le hρ1 with rfl | hρlt1
    · have : v = 1 := le_antisymm hv.2 hv.1
      subst this; exact hne (by simp [vs_effDist_one])
    · have hpos_int : 0 < ∫ u in ρ..1, H u * ((Fj u) ^ (M.n - 1) - (Fk u) ^ (M.n - 1)) :=
        intervalIntegral.integral_pos hρlt1 hprod_cont (fun u hu => hprod_nn u ⟨hu.1.le, hu.2⟩)
          ⟨v, hv, hpos_v⟩
      linarith
  intro j hj v hv
  have hsum := effDist_sum_one_sub B.θ hv.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m))] at hsum
  have hriv_sum : ∑ k ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M B.θ k v) =
      ((M.m : ℝ) - 1) * (1 - effDist M B.θ j v) := by
    have hcongr : ∑ k ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M B.θ k v) =
        ∑ _k ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M B.θ j v) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hpair k j (Finset.ne_of_mem_erase hk) hj v hv]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by have := M.hm; omega : 1 ≤ M.m), Nat.cast_one]
  rw [hriv_sum] at hsum
  unfold FrivOf
  have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
  field_simp [hm1]
  linarith

lemma rival_surplus_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSR : B.IsSR_BIC ρ hρ0 hρ1) {j : Fin M.m} (hj : j ≠ 0) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    surplus M (SPA ρ hρ0 hρ1) (effDist M B.θ j) v =
      srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) v := by
  have hsym := B.lem_redform_rival_symmetry hρ0 hρ1 hSR j hj
  unfold srivOf surplus
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hv0] at hu
  by_cases huρ : u < ρ
  · simp [alloc_SPA, huρ]
  · push Not at huρ
    simp only [alloc_SPA, not_lt.mpr huρ, ↓reduceIte]
    rw [hsym u ⟨huρ, hu.2.trans hv1⟩]

lemma srivOf_continuousOn {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSR : B.IsSR_BIC ρ hρ0 hρ1) :
    ContinuousOn (srivOf M ρ hρ0 hρ1 (effDist M B.θ 0)) (Icc 0 1) := by
  have heq : EqOn (srivOf M ρ hρ0 hρ1 (effDist M B.θ 0))
      (surplus M (SPA ρ hρ0 hρ1) (effDist M B.θ (rivalIdx M))) (Icc 0 1) :=
    fun v hv => (B.rival_surplus_eq hρ0 hρ1 hSR (rivalIdx_ne_zero M) hv.1 hv.2).symm
  exact ((surplus_continuousOn M (SPA ρ hρ0 hρ1) (effDist M B.θ (rivalIdx M))
    (vs_effDist_monotoneOn B.θ _) (fun x hx => effDist_nonneg B.θ _ hx)
    (fun x hx => effDist_le_one B.θ _ hx)).mono Icc_subset_Iic_self).congr heq

lemma sigma_continuousOn {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSR : B.IsSR_BIC ρ hρ0 hρ1) :
    ContinuousOn (B.sigma ρ hρ0 hρ1) (Icc 0 1) :=
  B.s1_continuous.continuousOn.sub (B.srivOf_continuousOn hρ0 hρ1 hSR)

lemma srivOf_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSR : B.IsSR_BIC ρ hρ0 hρ1) {x y : ℝ} (hx : x ∈ Icc ρ 1) (hy : y ∈ Icc ρ 1) :
    srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) y - srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) x =
      ∫ u in x..y, (FrivOf M (effDist M B.θ 0) u) ^ (M.n - 1) := by
  have hsym := B.lem_redform_rival_symmetry hρ0 hρ1 hSR (rivalIdx M) (rivalIdx_ne_zero M)
  rw [← B.rival_surplus_eq hρ0 hρ1 hSR (rivalIdx_ne_zero M) (hρ0.trans hx.1) hx.2,
    ← B.rival_surplus_eq hρ0 hρ1 hSR (rivalIdx_ne_zero M) (hρ0.trans hy.1) hy.2,
    surplus_sub M (SPA ρ hρ0 hρ1) _ (vs_effDist_monotoneOn B.θ _)
      (fun u hu => effDist_nonneg B.θ _ hu) hx.2 hy.2]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu_mem : u ∈ Icc ρ 1 := by
    rcases le_total x y with hxy | hyx
    · rw [uIcc_of_le hxy] at hu; exact ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
    · rw [uIcc_of_ge hyx] at hu; exact ⟨hy.1.trans hu.1, hu.2.trans hx.2⟩
  rw [alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hu_mem.1)), hsym u hu_mem]

lemma theta_eq_one_on_sigma_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hSR : B.IsSR_BIC ρ hρ0 hρ1) {y₁ y₂ : ℝ} (hy1_a : M.a ≤ y₁) (_hy12 : y₁ ≤ y₂) (hy2_1 : y₂ ≤ 1)
    (hpos : ∀ v ∈ Ioo y₁ y₂, 0 < B.sigma ρ hρ0 hρ1 v) :
    (∀ᵐ v ∂(volume.restrict (Icc y₁ y₂)), B.θ.θ 0 v = 1) ∧
    (∀ j : Fin M.m, j ≠ 0 → ∀ u ∈ Icc y₁ y₂, effDist M B.θ j u = effDist M B.θ j y₂) := by
  have hae : ∀ᵐ v ∂(volume.restrict (Icc y₁ y₂)), B.θ.θ 0 v = 1 := by
    have hSR_ae := (ae_restrict_iff' measurableSet_Icc).mp hSR
    have hne1 : ∀ᵐ v ∂volume, v ≠ y₁ := by simp [ae_iff, measure_singleton]
    have hne2 : ∀ᵐ v ∂volume, v ≠ y₂ := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hSR_ae, hne1, hne2] with v hvSR h1 h2 hmem
    have hv_oo : v ∈ Ioo y₁ y₂ := ⟨lt_of_le_of_ne hmem.1 (Ne.symm h1), lt_of_le_of_ne hmem.2 h2⟩
    have hv_icc : v ∈ Icc M.a 1 := ⟨hy1_a.trans hmem.1, hmem.2.trans hy2_1⟩
    have hσv : 0 < B.sigma ρ hρ0 hρ1 v := hpos v hv_oo
    have hriv0 : ∀ j : Fin M.m, j ≠ 0 → B.θ.θ j v = 0 := by
      intro j hj
      by_contra hne
      have hle := ((hvSR hv_icc).2 j hj (lt_of_le_of_ne (B.θ.hnonneg j v) (Ne.symm hne))).1
      rw [B.rival_surplus_eq hρ0 hρ1 hSR hj (M.ha0.trans hv_icc.1) hv_icc.2] at hle
      unfold sigma at hσv; linarith
    have hsum := B.θ.hsum v hv_icc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m))] at hsum
    have hzero : ∑ j ∈ Finset.univ.erase (0 : Fin M.m), B.θ.θ j v = 0 :=
      Finset.sum_eq_zero (fun j hj => hriv0 j (Finset.ne_of_mem_erase hj))
    linarith
  refine ⟨hae, fun j hj u hu => ?_⟩
  have hsub := effDist_sub B.θ j (hu.2.trans hy2_1) hy2_1
  have hzero : ∫ t in u..y₂, B.θ.θ j t * M.f t = 0 := by
    have hcongr : ∫ t in u..y₂, B.θ.θ j t * M.f t = ∫ _ in u..y₂, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hae' := (ae_restrict_iff' measurableSet_Icc).mp hae
      filter_upwards [hae'] with t ht hmem
      rw [uIoc_of_le hu.2] at hmem
      have ht_icc : t ∈ Icc M.a 1 := ⟨hy1_a.trans (hu.1.trans hmem.1.le), hmem.2.trans hy2_1⟩
      have h0_eq : B.θ.θ 0 t = 1 := ht ⟨hu.1.trans hmem.1.le, hmem.2⟩
      have hsum := B.θ.hsum t ht_icc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m)), h0_eq] at hsum
      have hrest0 : ∑ k ∈ Finset.univ.erase (0 : Fin M.m), B.θ.θ k t = 0 := by linarith
      have htj0 : B.θ.θ j t = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => B.θ.hnonneg k t)).mp hrest0 j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      rw [htj0, zero_mul]
    rw [hcongr]; simp
  linarith

/-- **Lemma R5.1(iii) (Single Initial `σ > 0` Interval)**:
In a covered market with `ρ < M.a` and Stage-2 SR `hSR`, strict preference `σ > 0` occurs on
at most a single initial interval `[M.a, v_hat)` (`v_hat ∈ [M.a, 1]`), with `σ ≤ 0` on `(v_hat, 1]`
(and at `v_hat` if `v_hat < 1`), and `θ₀ = 1` a.e. on `[M.a, v_hat]`. -/
theorem lem_redform_rival_symm_and_initial {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ < M.a)
    (hSR : B.IsSR_BIC ρ hρ0 (hρa.le.trans M.ha1.le)) :
    let hρ1 : ρ ≤ 1 := hρa.le.trans M.ha1.le
    (∀ j : Fin M.m, j ≠ 0 → ∀ v ∈ Icc ρ 1, effDist M B.θ j v = FrivOf M (effDist M B.θ 0) v) ∧
    ∃ v_hat ∈ Icc M.a 1,
      (∀ v ∈ Ico M.a v_hat, 0 < B.sigma ρ hρ0 hρ1 v) ∧
      (∀ v ∈ Ioc v_hat 1, B.sigma ρ hρ0 hρ1 v ≤ 0) ∧
      (v_hat < 1 → B.sigma ρ hρ0 hρ1 v_hat ≤ 0) ∧
      (∀ᵐ v ∂(volume.restrict (Icc M.a v_hat)), B.θ.θ 0 v = 1) := by
  intro hρ1
  have hsym := B.lem_redform_rival_symmetry hρ0 hρ1 hSR
  refine ⟨hsym, ?_⟩
  let σ := B.sigma ρ hρ0 hρ1
  have hσ_cont : ContinuousOn σ (Icc M.a 1) :=
    (B.sigma_continuousOn hρ0 hρ1 hSR).mono (Icc_subset_Icc_left M.ha0)
  have hno_pos_from_nonpos : ∀ y₁ y₂ : ℝ, M.a ≤ y₁ → y₁ < y₂ → y₂ ≤ 1 →
      σ y₁ ≤ 0 → (∀ v ∈ Ioo y₁ y₂, 0 < σ v) → (y₂ = 1 ∨ σ y₂ ≤ 0) → False := by
    intro y₁ y₂ hy1_a hy12 hy2_1 hσy1 hpos hright
    have hconst := (B.theta_eq_one_on_sigma_pos hρ0 hρ1 hSR hy1_a hy12.le hy2_1 hpos).2
      (rivalIdx M) (rivalIdx_ne_zero M)
    have hFriv_const : ∀ u ∈ Icc y₁ y₂, FrivOf M (effDist M B.θ 0) u = FrivOf M (effDist M B.θ 0) y₂ := by
      intro u hu
      rw [← hsym (rivalIdx M) (rivalIdx_ne_zero M) u ⟨hρa.le.trans (hy1_a.trans hu.1), hu.2.trans hy2_1⟩,
        ← hsym (rivalIdx M) (rivalIdx_ne_zero M) y₂ ⟨hρa.le.trans (hy1_a.trans hy12.le), hy2_1⟩]
      exact hconst u hu
    set c := (FrivOf M (effDist M B.θ 0) y₂) ^ (M.n - 1)
    have hsriv_aff : ∀ v ∈ Icc y₁ y₂,
        srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) v - srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) y₁ =
          c * (v - y₁) := by
      intro v hv
      rw [B.srivOf_sub hρ0 hρ1 hSR ⟨hρa.le.trans hy1_a, hy12.le.trans hy2_1⟩
        ⟨hρa.le.trans (hy1_a.trans hv.1), hv.2.trans hy2_1⟩]
      have hcongr : ∫ u in y₁..v, (FrivOf M (effDist M B.θ 0) u) ^ (M.n - 1) = ∫ _ in y₁..v, c := by
        apply intervalIntegral.integral_congr
        intro u hu; rw [uIcc_of_le hv.1] at hu
        dsimp only [c]; rw [hFriv_const u ⟨hu.1, hu.2.trans hv.2⟩]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    let mid := (y₁ + y₂) / 2
    have hmid_oo : mid ∈ Ioo y₁ y₂ := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hσ_mid : 0 < σ mid := hpos mid hmid_oo
    rcases hright with rfl | hσy2
    · have hc1 : c = 1 := by
        dsimp only [c]
        rw [← hsym (rivalIdx M) (rivalIdx_ne_zero M) 1 ⟨hρ1, le_rfl⟩, vs_effDist_one, one_pow]
      have h1 := hsriv_aff mid (Ioo_subset_Icc_self hmid_oo)
      rw [hc1, one_mul] at h1
      have hlip := B.s1_sub_le y₁ mid hmid_oo.1.le
      have hσ_le : σ mid ≤ σ y₁ := by unfold σ sigma; linarith
      linarith
    · have hconv := B.s1_convex.2 (Set.mem_univ y₁) (Set.mem_univ y₂)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid_eq : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = mid := by
        dsimp only [mid]; simp only [smul_eq_mul]; ring
      rw [hmid_eq] at hconv
      have h1 := hsriv_aff mid (Ioo_subset_Icc_self hmid_oo)
      have h2 := hsriv_aff y₂ (right_mem_Icc.mpr hy12.le)
      have hmid_sub : mid - y₁ = (1 / 2 : ℝ) * (y₂ - y₁) := by dsimp [mid]; ring
      rw [hmid_sub] at h1
      have hsriv_mid : srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) mid =
          (1 / 2 : ℝ) * srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) y₁ +
          (1 / 2 : ℝ) * srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) y₂ := by linarith
      simp only [smul_eq_mul] at hconv
      have hσ_le : σ mid ≤ (1 / 2 : ℝ) * σ y₁ + (1 / 2 : ℝ) * σ y₂ := by
        unfold σ sigma; linarith
      linarith
  by_cases hex : ∃ v ∈ Ioo M.a 1, 0 < σ v
  · obtain ⟨v0, hv0_oo, hv0_pos⟩ := hex
    let S0 : Set ℝ := {M.a} ∪ {u ∈ Icc M.a v0 | σ u ≤ 0}
    let SR0 : Set ℝ := {1} ∪ {u ∈ Icc v0 1 | σ u ≤ 0}
    have hS0_cl : IsClosed S0 := isClosed_singleton.union
      ((hσ_cont.mono (Icc_subset_Icc_right hv0_oo.2.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    have hSR0_cl : IsClosed SR0 := isClosed_singleton.union
      ((hσ_cont.mono (Icc_subset_Icc_left hv0_oo.1.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    let y1 := sSup S0
    let y2 := sInf SR0
    have hy1_in : y1 ∈ S0 := by
      rw [← hS0_cl.closure_eq]
      exact csSup_mem_closure ⟨M.a, Or.inl rfl⟩
        ⟨v0, fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv0_oo.1.le; exact h.2⟩
    have hy2_in : y2 ∈ SR0 := by
      rw [← hSR0_cl.closure_eq]
      exact csInf_mem_closure ⟨1, Or.inl rfl⟩
        ⟨v0, fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv0_oo.2.le; exact h.1⟩
    have hy1_ge : M.a ≤ y1 := le_csSup ⟨v0, fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv0_oo.1.le; exact h.2⟩ (Or.inl rfl)
    have hy1_lt : y1 < v0 := lt_of_le_of_ne
      (csSup_le ⟨M.a, Or.inl rfl⟩ (fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv0_oo.1.le; exact h.2))
      (fun h => by rw [h] at hy1_in; rcases hy1_in with h1 | ⟨_, h2⟩; linarith [hv0_oo.1, mem_singleton_iff.mp h1]; linarith)
    have hy2_gt : v0 < y2 := lt_of_le_of_ne
      (le_csInf ⟨1, Or.inl rfl⟩ (fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv0_oo.2.le; exact h.1))
      (fun h => by rw [← h] at hy2_in; rcases hy2_in with h1 | ⟨_, h2⟩; linarith [hv0_oo.2, mem_singleton_iff.mp h1]; linarith)
    have hy2_le : y2 ≤ 1 := csInf_le ⟨v0, fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv0_oo.2.le; exact h.1⟩ (Or.inl rfl)
    have hpos_y12 : ∀ u ∈ Ioo y1 y2, 0 < σ u := by
      intro u hu
      by_contra hle; push Not at hle
      rcases le_total u v0 with h | h
      · exact not_le.mpr hu.1 (le_csSup ⟨v0, fun z hz => by rcases hz with rfl | ⟨hz', _⟩; exact hv0_oo.1.le; exact hz'.2⟩
          (Or.inr ⟨⟨hy1_ge.trans hu.1.le, h⟩, hle⟩))
      · exact not_le.mpr hu.2 (csInf_le ⟨v0, fun z hz => by rcases hz with rfl | ⟨hz', _⟩; exact hv0_oo.2.le; exact hz'.1⟩
          (Or.inr ⟨⟨h, hu.2.le.trans hy2_le⟩, hle⟩))
    have hy2_right : y2 = 1 ∨ σ y2 ≤ 0 := by
      rcases hy2_in with h1 | ⟨_, h2⟩
      · exact Or.inl (mem_singleton_iff.mp h1)
      · exact Or.inr h2
    have hσy1_pos : 0 < σ y1 := by
      by_contra hle; push Not at hle
      exact hno_pos_from_nonpos y1 y2 hy1_ge (hy1_lt.trans hy2_gt) hy2_le hle hpos_y12 hy2_right
    have hy1_eq_a : y1 = M.a := by
      rcases hy1_in with h1 | ⟨_, h2⟩
      · exact mem_singleton_iff.mp h1
      · linarith
    have hσa_pos : 0 < σ M.a := by rwa [← hy1_eq_a]
    have hle_above : ∀ v ∈ Ioc y2 1, σ v ≤ 0 := by
      intro v hv
      by_contra hpos_v; push Not at hpos_v
      have hy2_le0 : σ y2 ≤ 0 := by
        rcases hy2_right with h1 | h2
        · linarith [hv.1, hv.2]
        · exact h2
      obtain ⟨v', hv'_oo, hv'_pos⟩ : ∃ v' ∈ Ioo y2 1, 0 < σ v' := by
        rcases lt_or_eq_of_le hv.2 with hlt | rfl
        · exact ⟨v, ⟨hv.1, hlt⟩, hpos_v⟩
        · have hnhds := (hσ_cont 1 (right_mem_Icc.mpr M.ha1.le)).preimage_mem_nhdsWithin (Ioi_mem_nhds hpos_v)
          rw [Metric.mem_nhdsWithin_iff] at hnhds
          obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
          let w := max ((y2 + 1) / 2) (1 - δ / 2)
          have hw_gt : y2 < w := lt_of_lt_of_le (by linarith [hv.1]) (le_max_left _ _)
          have hw_lt : w < 1 := max_lt (by linarith [hv.1]) (by linarith)
          refine ⟨w, ⟨hw_gt, hw_lt⟩, hδ ⟨?_, ⟨(hy1_ge.trans (hy1_lt.trans hy2_gt).le).trans hw_gt.le, hw_lt.le⟩⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt)]
          linarith [le_max_right ((y2 + 1) / 2) (1 - δ / 2)]
      let SL' : Set ℝ := {u ∈ Icc y2 v' | σ u ≤ 0}
      let SR' : Set ℝ := {1} ∪ {u ∈ Icc v' 1 | σ u ≤ 0}
      have hSL'_cl : IsClosed SL' :=
        (hσ_cont.mono (Icc_subset_Icc (hy1_ge.trans (hy1_lt.trans hy2_gt).le) hv'_oo.2.le)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      have hSR'_cl : IsClosed SR' := isClosed_singleton.union
        ((hσ_cont.mono (Icc_subset_Icc_left ((hy1_ge.trans (hy1_lt.trans hy2_gt).le).trans hv'_oo.1.le))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic)
      let z1 := sSup SL'
      let z2 := sInf SR'
      have hz1_in : z1 ∈ SL' := by
        rw [← hSL'_cl.closure_eq]
        exact csSup_mem_closure ⟨y2, ⟨le_rfl, hv'_oo.1.le⟩, hy2_le0⟩ ⟨v', fun u hu => hu.1.2⟩
      have hz2_in : z2 ∈ SR' := by
        rw [← hSR'_cl.closure_eq]
        exact csInf_mem_closure ⟨1, Or.inl rfl⟩ ⟨v', fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv'_oo.2.le; exact h.1⟩
      have hz1_lt : z1 < v' := lt_of_le_of_ne hz1_in.1.2 (fun h => by rw [h] at hz1_in; linarith [hz1_in.2])
      have hz2_gt : v' < z2 := lt_of_le_of_ne
        (le_csInf ⟨1, Or.inl rfl⟩ (fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv'_oo.2.le; exact h.1))
        (fun h => by rw [← h] at hz2_in; rcases hz2_in with h1 | ⟨_, h2⟩; linarith [hv'_oo.2, mem_singleton_iff.mp h1]; linarith)
      have hz2_le : z2 ≤ 1 := csInf_le ⟨v', fun u hu => by rcases hu with rfl | ⟨h, _⟩; exact hv'_oo.2.le; exact h.1⟩ (Or.inl rfl)
      have hpos_z : ∀ u ∈ Ioo z1 z2, 0 < σ u := by
        intro u hu
        by_contra hle; push Not at hle
        rcases le_total u v' with h | h
        · exact not_le.mpr hu.1 (le_csSup ⟨v', fun w hw => hw.1.2⟩ ⟨⟨hz1_in.1.1.trans hu.1.le, h⟩, hle⟩)
        · exact not_le.mpr hu.2 (csInf_le ⟨v', fun w hw => by rcases hw with rfl | ⟨hw', _⟩; exact hv'_oo.2.le; exact hw'.1⟩
            (Or.inr ⟨⟨h, hu.2.le.trans hz2_le⟩, hle⟩))
      exact hno_pos_from_nonpos z1 z2 ((hy1_ge.trans (hy1_lt.trans hy2_gt).le).trans hz1_in.1.1)
        (hz1_lt.trans hz2_gt) hz2_le hz1_in.2 hpos_z
        (by rcases hz2_in with h1 | ⟨_, h2⟩; exact Or.inl (mem_singleton_iff.mp h1); exact Or.inr h2)
    have hpos_ico : ∀ v ∈ Ico M.a y2, 0 < σ v := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · exact hσa_pos
      · exact hpos_y12 v ⟨by rwa [hy1_eq_a], hv.2⟩
    have hy2_mem : y2 ∈ Icc M.a 1 := ⟨(hy1_eq_a ▸ hy1_lt).le.trans hy2_gt.le, hy2_le⟩
    have hθ1 := (B.theta_eq_one_on_sigma_pos hρ0 hρ1 hSR le_rfl hy2_mem.1 hy2_le
      (fun v hv => hpos_ico v ⟨hv.1.le, hv.2⟩)).1
    exact ⟨y2, hy2_mem, hpos_ico, hle_above,
      fun hlt => hy2_right.resolve_left hlt.ne, hθ1⟩
  · push Not at hex
    have hle_all : ∀ v ∈ Icc M.a 1, σ v ≤ 0 := by
      intro v hv
      have hcl : v ∈ closure (Ioo M.a 1) := by rw [closure_Ioo M.ha1.ne]; exact hv
      have : (𝓝[Ioo M.a 1] v).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have htend : Tendsto σ (𝓝[Ioo M.a 1] v) (𝓝 (σ v)) :=
        (hσ_cont v hv).mono_left (nhdsWithin_mono v Ioo_subset_Icc_self)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hex)
    refine ⟨M.a, left_mem_Icc.mpr M.ha1.le, fun v hv => absurd hv.1 (not_le.mpr hv.2),
      fun v hv => hle_all v ⟨hv.1.le, hv.2⟩, fun _ => hle_all M.a (left_mem_Icc.mpr M.ha1.le), ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with v hv hmem
    exact absurd (le_antisymm hmem.2 hmem.1) hv

/-! ### Part 4: Discontinuous `x₁` Above `v_hat` — Lemma R5.1(iv) -/

/-- Any set `E ⊆ ℝ` has at most countably many isolated points. -/
private lemma countable_isolated_points (E : Set ℝ) :
    {v ∈ E | ∃ δ > 0, Metric.ball v δ ∩ E = {v}}.Countable := by
  let Iso := {v ∈ E | ∃ δ > 0, Metric.ball v δ ∩ E = {v}}
  have hex_rat : ∀ v : Iso, ∃ p : ℚ × ℚ, (p.1 : ℝ) < v.1 ∧ (v.1 : ℝ) < p.2 ∧
      Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ E = {v.1} := by
    rintro ⟨v, hvE, δ, hδ, hball⟩
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (show v - δ < v by linarith)
    obtain ⟨q2, hq2_gt, hq2_lt⟩ := exists_rat_btwn (show v < v + δ by linarith)
    refine ⟨(q1, q2), hq1_lt, hq2_gt, ?_⟩
    ext u; simp only [mem_inter_iff, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, huE⟩
      have hu_ball : u ∈ Metric.ball v δ ∩ E := by
        refine ⟨?_, huE⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      rw [hball, mem_singleton_iff] at hu_ball
      exact hu_ball
    · rintro rfl; exact ⟨⟨hq1_lt, hq2_gt⟩, hvE⟩
  choose f hf using hex_rat
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := (hf x).2.2
    have h2 := (hf y).2.2
    rw [hxy] at h1
    have hsing : ({x.1} : Set ℝ) = {y.1} := h1.symm.trans h2
    exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hsing)
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

/-- **Lemma R5.1(iv) (Allocation Matching Above `v_hat` Even with Discontinuous `x₁`)**:
On `[v_hat, 1]`, for a.e. active visitor `v` (`0 < θ₀(v)`), both `s₁(v) = s_riv(v)` and
`x₁(v) = F_riv(v)^(n - 1)` hold — without assuming continuity of `x₁`. -/
theorem lem_redform_above_vhat {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ < M.a)
    (hSR : B.IsSR_BIC ρ hρ0 (hρa.le.trans M.ha1.le))
    {v_hat : ℝ} (hv_hat : v_hat ∈ Icc M.a 1)
    (hσ_le : ∀ v ∈ Ioc v_hat 1, B.sigma ρ hρ0 (hρa.le.trans M.ha1.le) v ≤ 0) :
    let hρ1 : ρ ≤ 1 := hρa.le.trans M.ha1.le
    ∀ᵐ v ∂(volume.restrict (Icc v_hat 1)),
      0 < B.θ.θ 0 v →
        B.s1 v = srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) v ∧
        B.x1 v = (FrivOf M (effDist M B.θ 0) v) ^ (M.n - 1) := by
  intro hρ1
  let σ := B.sigma ρ hρ0 hρ1
  let E : Set ℝ := {v ∈ Icc v_hat 1 | σ v = 0}
  let Iso := {v ∈ E | ∃ δ > 0, Metric.ball v δ ∩ E = {v}}
  have hIso_null : volume Iso = 0 := (countable_isolated_points E).measure_zero volume
  have hDiff_null : volume {v : ℝ | ¬ HasDerivAt B.s1 (B.x1 v) v} = 0 :=
    B.countable_not_hasDerivAt_s1.measure_zero volume
  have hae_not_Iso : ∀ᵐ v ∂volume, v ∉ Iso := compl_mem_ae_iff.mpr hIso_null
  have hae_diff : ∀ᵐ v ∂volume, HasDerivAt B.s1 (B.x1 v) v := by
    filter_upwards [compl_mem_ae_iff.mpr hDiff_null] with v hv; exact of_not_not hv
  have hne_vh : ∀ᵐ v ∂volume, v ≠ v_hat := by simp [ae_iff, measure_singleton]
  have hne_1 : ∀ᵐ v ∂volume, v ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
  have hSR_ae := (ae_restrict_iff' measurableSet_Icc).mp hSR
  have hsym := B.lem_redform_rival_symmetry hρ0 hρ1 hSR
  have hFriv_cont : ContinuousOn (FrivOf M (effDist M B.θ 0)) (Icc ρ 1) :=
    ((effDist_continuousOn B.θ (rivalIdx M)).mono Icc_subset_Iic_self).congr
      (fun u hu => (hsym (rivalIdx M) (rivalIdx_ne_zero M) u hu).symm)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hSR_ae, hae_not_Iso, hae_diff, hne_vh, hne_1] with v hvSR hv_niso hv_diff hvh hv1 hv_mem hpos
  have hv_gt_vh : v_hat < v := lt_of_le_of_ne hv_mem.1 (Ne.symm hvh)
  have hv_lt_1 : v < 1 := lt_of_le_of_ne hv_mem.2 hv1
  have hv_icc : v ∈ Icc M.a 1 := ⟨hv_hat.1.trans hv_mem.1, hv_mem.2⟩
  have hge := (hvSR hv_icc).1 hpos (rivalIdx M) (rivalIdx_ne_zero M)
  rw [B.rival_surplus_eq hρ0 hρ1 hSR (rivalIdx_ne_zero M) (M.ha0.trans hv_icc.1) hv_icc.2] at hge
  have hle : σ v ≤ 0 := hσ_le v ⟨hv_gt_vh, hv_mem.2⟩
  have hσv0 : σ v = 0 := by unfold σ sigma at hle ⊢; linarith
  have hs_eq : B.s1 v = srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) v := by
    unfold σ sigma at hσv0; linarith
  refine ⟨hs_eq, ?_⟩
  have hv_gt_ρ : ρ < v := hρa.trans_le hv_icc.1
  have hderiv_riv : HasDerivAt (srivOf M ρ hρ0 hρ1 (effDist M B.θ 0))
      ((FrivOf M (effDist M B.θ 0) v) ^ (M.n - 1)) v := by
    have heq_nhds : srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) =ᶠ[𝓝 v]
        fun w => srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) ρ +
          ∫ u in ρ..w, (FrivOf M (effDist M B.θ 0) u) ^ (M.n - 1) := by
      filter_upwards [Ioo_mem_nhds hv_gt_ρ hv_lt_1] with w hw
      linarith [B.srivOf_sub hρ0 hρ1 hSR (left_mem_Icc.mpr hρ1) (Ioo_subset_Icc_self hw)]
    have hcont_pow : ContinuousOn (fun u => (FrivOf M (effDist M B.θ 0) u) ^ (M.n - 1)) (Icc ρ 1) :=
      hFriv_cont.pow (M.n - 1)
    have hint_v : IntervalIntegrable (fun u => (FrivOf M (effDist M B.θ 0) u) ^ (M.n - 1)) volume ρ v :=
      (hcont_pow.mono (Icc_subset_Icc_right hv_lt_1.le)).intervalIntegrable_of_Icc hv_gt_ρ.le
    have hsm : StronglyMeasurableAtFilter (fun u => (FrivOf M (effDist M B.θ 0) u) ^ (M.n - 1))
        (𝓝 v) volume :=
      (hcont_pow.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v ⟨hv_gt_ρ, hv_lt_1⟩
    have hc : ContinuousAt (fun u => (FrivOf M (effDist M B.θ 0) u) ^ (M.n - 1)) v :=
      hcont_pow.continuousAt (Icc_mem_nhds hv_gt_ρ hv_lt_1)
    exact ((intervalIntegral.integral_hasDerivAt_right hint_v hsm hc).const_add _).congr_of_eventuallyEq heq_nhds
  have hderiv_σ : HasDerivAt σ (B.x1 v - (FrivOf M (effDist M B.θ 0) v) ^ (M.n - 1)) v :=
    hv_diff.sub hderiv_riv
  have hvE : v ∈ E := ⟨hv_mem, hσv0⟩
  have hacc : ∀ n : ℕ, ∃ u ∈ E, u ≠ v ∧ dist u v < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hall; push Not at hall
    apply hv_niso
    refine ⟨hvE, 1 / ((n : ℝ) + 1), hpos_n, ?_⟩
    ext u; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
    constructor
    · rintro ⟨hd, huE⟩
      by_contra hne
      exact not_lt.mpr (hall u huE hne) hd
    · rintro rfl; exact ⟨by simpa using hpos_n, hvE⟩
  choose u huE hune hudist using hacc
  have hu_tendsto : Tendsto u atTop (𝓝[≠] v) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hune⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => (hudist n).trans ?_⟩
    have h1 : 1 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN (by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have hslope_lim : Tendsto (fun n => slope σ v (u n)) atTop
      (𝓝 (B.x1 v - (FrivOf M (effDist M B.θ 0) v) ^ (M.n - 1))) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv_σ).comp hu_tendsto
  have hslope_zero : (fun n => slope σ v (u n)) = fun _ => (0 : ℝ) := by
    ext n; rw [slope_def_field, (huE n).2, hσv0, sub_self, zero_div]
  rw [hslope_zero] at hslope_lim
  have hzero : B.x1 v - (FrivOf M (effDist M B.θ 0) v) ^ (M.n - 1) = 0 :=
    tendsto_nhds_unique hslope_lim tendsto_const_nhds
  linarith

/-- **Lemma R5.1 (`lem_redform`, Reduced-Form Reduction for Arbitrary Anonymous Mechanisms)**:
Combines parts (i)–(iv) for any `AnonymousBICMech M` in a Stage-2 SR continuation against rivals
at `SPA(ρ)` (`0 ≤ ρ < M.a`, `0 < M.a`). -/
theorem lem_redform (ha : 0 < M.a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ < M.a)
    (hSR : B.IsSR_BIC ρ hρ0 (hρa.le.trans M.ha1.le)) :
    let hρ1 : ρ ≤ 1 := hρa.le.trans M.ha1.le
    -- (i) Border's inequality for `x₁_eq`
    (∀ t ∈ Icc M.a 1, ∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u) ≤
      (1 - (effDist M B.θ 0 t) ^ M.n) / (M.n : ℝ)) ∧
    -- (ii) Convexity, monotonicity, 1-Lipschitzness, selection `x₁`, envelope, and revenue
    ConvexOn ℝ Set.univ B.s1 ∧ Monotone B.s1 ∧ LipschitzWith 1 B.s1 ∧
    Monotone B.x1 ∧ (∀ v, B.x1 v ∈ Icc (0 : ℝ) 1) ∧
    (∀ v ∈ Icc M.a 1, B.s1 v = B.s1 M.a + ∫ u in M.a..v, B.x1 u) ∧
    (∀ᵐ v ∂(volume.restrict (Icc M.a 1)), 0 < B.θ.θ 0 v → B.x1_eq v = B.x1 v) ∧
    B.sellerRev = (M.n : ℝ) * ∫ v in M.a..1, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v ∧
    -- (iii)–(iv) Rival symmetry, single initial `σ > 0` interval `[a, v_hat)`, and matching above `v_hat`
    (∀ j : Fin M.m, j ≠ 0 → ∀ v ∈ Icc ρ 1, effDist M B.θ j v = FrivOf M (effDist M B.θ 0) v) ∧
    ∃ v_hat ∈ Icc M.a 1,
      (∀ v ∈ Ico M.a v_hat, 0 < B.sigma ρ hρ0 hρ1 v) ∧
      (∀ v ∈ Ioc v_hat 1, B.sigma ρ hρ0 hρ1 v ≤ 0) ∧
      (v_hat < 1 → B.sigma ρ hρ0 hρ1 v_hat ≤ 0) ∧
      (∀ᵐ v ∂(volume.restrict (Icc M.a v_hat)), B.θ.θ 0 v = 1) ∧
      (∀ᵐ v ∂(volume.restrict (Icc v_hat 1)), 0 < B.θ.θ 0 v →
        B.s1 v = srivOf M ρ hρ0 hρ1 (effDist M B.θ 0) v ∧
        B.x1 v = (FrivOf M (effDist M B.θ 0) v) ^ (M.n - 1)) := by
  intro hρ1
  have h2 := B.lem_redform_surplus ha
  have h3 := B.lem_redform_rival_symm_and_initial hρ0 hρa hSR
  obtain ⟨v_hat, hv_hat, hpos, hle, hle_vh, hθ1⟩ := h3.2
  have h4 := B.lem_redform_above_vhat hρ0 hρa hSR hv_hat hle
  exact ⟨fun t ht => B.lem_redform_border ha ht,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2,
    h3.1, ⟨v_hat, hv_hat, hpos, hle, hle_vh, hθ1, h4⟩⟩

/-! ### Part 5: Quantity-Path Reduction and End-to-End Remark 1 -/

/-- **Quantity-path reduction for an arbitrary `AnonymousBICMech M`** against rivals at `SPA(ρ)`
with `0 ≤ ρ < M.a` (`0 < M.a`): yields `(q0, t0, ℓ, t)` satisfying `t0 + (m - 1) q0 = 1`,
`BorderFeasible M q0 t`, `0 ≤ ℓ`, `n * M.a * (E(q0) + η) ≤ ℓ`, and
`B.sellerRev = pathRev M P.P ρ q0 t0 ℓ t`. -/
theorem bic_quantity_path_reduction (ha : 0 < M.a) (P : M.InverseDemand)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ < M.a)
    (hSR : B.IsSR_BIC ρ hρ0 (hρa.le.trans M.ha1.le)) :
    ∃ (q0 t0 ℓ : ℝ) (t : ℝ → ℝ),
      0 ≤ t0 ∧ t0 ≤ 1 ∧
      t0 + ((M.m : ℝ) - 1) * q0 = 1 ∧
      0 ≤ ℓ ∧
      MonotoneOn t (Icc 0 q0) ∧
      (∀ q ∈ Icc (0 : ℝ) q0, 0 ≤ t q ∧ t q ≤ t0) ∧
      BorderFeasible M q0 t ∧
      (M.n : ℝ) * M.a * (excessSupply M t q0 + cm_convexityGap M.n q0 t0) ≤ ℓ ∧
      B.sellerRev = pathRev M P.P ρ q0 t0 ℓ t := by
  have hρ1 : ρ ≤ 1 := hρa.le.trans M.ha1.le
  obtain ⟨_, _, _, _, _, _, _, hborder_x1, hrev_x1⟩ := B.lem_redform_surplus ha
  have h3 := B.lem_redform_rival_symm_and_initial hρ0 hρa hSR
  have hsym := h3.1
  obtain ⟨v_hat, hv_hat, hpos_ico, hσ_le_above, hσ_le_vh, hθ1_below⟩ := h3.2
  have habove := B.lem_redform_above_vhat hρ0 hρa hSR hv_hat hσ_le_above
  let F1 : ℝ → ℝ := effDist M B.θ 0
  let F_riv : ℝ → ℝ := FrivOf M F1
  let T : ℝ → ℝ := fun v => 1 - F1 v
  let q : ℝ → ℝ := fun v => 1 - F_riv v
  let w1 : ℝ → ℝ := fun v => B.θ.θ 0 v * M.f v
  let w_riv : ℝ → ℝ := fun v => ((1 - B.θ.θ 0 v) / ((M.m : ℝ) - 1)) * M.f v
  let q0 : ℝ := q v_hat
  let t0 : ℝ := T M.a
  let vOfQ : ℝ → ℝ := fun qval => sInf {v ∈ Icc v_hat 1 | q v ≤ qval}
  let t : ℝ → ℝ := fun qval => T (vOfQ qval)
  let ℓ : ℝ := (M.n : ℝ) * ρ * (1 - q0) ^ (M.n - 1) * (t0 - T v_hat) -
    (M.n : ℝ) * ∫ v in M.a..v_hat, (v * B.x1 v - B.s1 v) * w1 v
  -- Basic integrability, mass conservation, and quantile properties
  have hw1_int : IntegrableOn w1 (Icc M.a 1) := visit_mul_f_integrableOn M B.θ 0
  have hw1_nn : ∀ v ∈ Icc M.a 1, 0 ≤ w1 v := fun v hv =>
    mul_nonneg (B.θ.hnonneg 0 v) (M.f_nonneg_Iic hv.2)
  have hwriv_int : IntegrableOn w_riv (Icc M.a 1) := by
    have h1 : IntegrableOn (fun v => (M.f v - w1 v) / ((M.m : ℝ) - 1)) (Icc M.a 1) :=
      ((f_integrableOn M).sub hw1_int).div_const ((M.m : ℝ) - 1)
    exact h1.congr_fun (fun v _ => by dsimp only [w_riv, w1]; ring) measurableSet_Icc
  have hwriv_nn : ∀ v ∈ Icc M.a 1, 0 ≤ w_riv v := fun v hv =>
    mul_nonneg (div_nonneg (sub_nonneg.mpr (B.θ.le_one 0 hv)) M.m_sub_one_pos_real.le)
      (M.f_nonneg_Iic hv.2)
  have hmass : ∀ v ∈ Icc M.a 1, T v + ((M.m : ℝ) - 1) * q v = 1 - M.F v := by
    intro v hv
    have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
    dsimp only [T, q, F_riv, FrivOf]; field_simp [hm1]; ring
  have hq_eq_int : ∀ v ∈ Icc M.a 1, q v = ∫ u in v..1, w_riv u := by
    intro v hv
    have h1 : T v = ∫ u in v..1, w1 u := by dsimp only [T, F1, effDist, w1]; ring
    have h2 : 1 - M.F v = ∫ u in v..1, M.f u := by rw [M.integral_f hv.2 le_rfl, M.hF_1]
    have h3 : ((M.m : ℝ) - 1) * ∫ u in v..1, w_riv u = (∫ u in v..1, M.f u) - ∫ u in v..1, w1 u := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (M.f_intervalIntegrable hv.2 le_rfl)
          (B.θ.mul_f_intervalIntegrable 0 hv.2 le_rfl)]
      apply intervalIntegral.integral_congr; intro u _
      have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
      dsimp only [w_riv, w1]; field_simp [hm1]
    have hm := hmass v hv
    have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
    exact mul_left_cancel₀ hm1 (by linarith)
  have hFriv_const_below : ∀ v ∈ Icc ρ v_hat, F_riv v = 1 - q0 := by
    intro v hv
    have h1 : F_riv v = effDist M B.θ (rivalIdx M) v :=
      (hsym (rivalIdx M) (rivalIdx_ne_zero M) v ⟨hv.1, hv.2.trans hv_hat.2⟩).symm
    have h2 : 1 - q0 = effDist M B.θ (rivalIdx M) v_hat := by
      dsimp only [q0, q]; rw [sub_sub_cancel]
      exact (hsym (rivalIdx M) (rivalIdx_ne_zero M) v_hat ⟨hρa.le.trans hv_hat.1, hv_hat.2⟩).symm
    rw [h1, h2]
    have hsub := effDist_sub B.θ (rivalIdx M) (hv.2.trans hv_hat.2) hv_hat.2
    have hzero : ∫ u in v..v_hat, B.θ.θ (rivalIdx M) u * M.f u = 0 := by
      have hae_1 := (ae_restrict_iff' measurableSet_Icc).mp hθ1_below
      have hcongr : ∫ u in v..v_hat, B.θ.θ (rivalIdx M) u * M.f u = ∫ _ in v..v_hat, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae_1] with u hu hmem
        rw [uIoc_of_le hv.2] at hmem
        by_cases hua : u < M.a
        · rw [M.hf_below u hua, mul_zero]
        · push Not at hua
          have hu_icc : u ∈ Icc M.a 1 := ⟨hua, hmem.2.trans hv_hat.2⟩
          have h0_eq : B.θ.θ 0 u = 1 := hu ⟨hua, hmem.2⟩
          have hsum := B.θ.hsum u hu_icc
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m)), h0_eq] at hsum
          have hrest0 : ∑ k ∈ Finset.univ.erase (0 : Fin M.m), B.θ.θ k u = 0 := by linarith
          have hriv0 : B.θ.θ (rivalIdx M) u = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => B.θ.hnonneg k u)).mp hrest0 (rivalIdx M)
              (Finset.mem_erase.mpr ⟨rivalIdx_ne_zero M, Finset.mem_univ _⟩)
          rw [hriv0, zero_mul]
      rw [hcongr]; simp
    linarith
  have hsriv_vhat : srivOf M ρ hρ0 hρ1 F1 v_hat = (v_hat - ρ) * (1 - q0) ^ (M.n - 1) := by
    have h0 : srivOf M ρ hρ0 hρ1 F1 ρ = 0 := by
      rw [← B.rival_surplus_eq hρ0 hρ1 hSR (rivalIdx_ne_zero M) hρ0 hρ1,
        surplus_zero_of_le_r M (SPA ρ hρ0 hρ1) _ hρ0 le_rfl]
    have hsub := B.srivOf_sub hρ0 hρ1 hSR (left_mem_Icc.mpr hρ1) ⟨hρa.le.trans hv_hat.1, hv_hat.2⟩
    have hcongr : ∫ u in ρ..v_hat, (F_riv u) ^ (M.n - 1) = ∫ _ in ρ..v_hat, (1 - q0) ^ (M.n - 1) := by
      apply intervalIntegral.integral_congr
      intro u hu; rw [uIcc_of_le (hρa.le.trans hv_hat.1)] at hu
      dsimp only; rw [hFriv_const_below u hu]
    rw [h0, sub_zero, hcongr, intervalIntegral.integral_const, smul_eq_mul] at hsub
    exact hsub
  have hmass_a : t0 + ((M.m : ℝ) - 1) * q0 = 1 := by
    have h := hmass M.a (left_mem_Icc.mpr M.ha1.le)
    rw [M.hF_a, sub_zero] at h
    have hqa : q M.a = q0 := by dsimp only [q]; rw [hFriv_const_below M.a ⟨hρa.le, hv_hat.1⟩]; ring
    rwa [hqa] at h
  have ht0_mem : t0 ∈ Icc (0 : ℝ) 1 := by
    have hF := effDist_mem_Icc M B.θ 0 M.ha1.le
    dsimp only [t0, T, F1]; exact ⟨by linarith [hF.2], by linarith [hF.1]⟩
  have hq0_mem : q0 ∈ Icc (0 : ℝ) 1 := by
    have hF := effDist_mem_Icc M B.θ (rivalIdx M) hv_hat.2
    have heq : F_riv v_hat = effDist M B.θ (rivalIdx M) v_hat :=
      (hsym (rivalIdx M) (rivalIdx_ne_zero M) v_hat ⟨hρa.le.trans hv_hat.1, hv_hat.2⟩).symm
    dsimp only [q0, q]; rw [heq]; exact ⟨by linarith [hF.2], by linarith [hF.1]⟩
  have hq_cont : ContinuousOn q (Icc v_hat 1) := by
    have heq : EqOn q (fun v => 1 - effDist M B.θ (rivalIdx M) v) (Icc v_hat 1) :=
      fun v hv => by dsimp only [q]; rw [hsym (rivalIdx M) (rivalIdx_ne_zero M) v ⟨hρa.le.trans (hv_hat.1.trans hv.1), hv.2⟩]
    exact (continuousOn_const.sub ((effDist_continuousOn B.θ (rivalIdx M)).mono Icc_subset_Iic_self)).congr heq
  have hFriv_cont : ContinuousOn F_riv (Icc v_hat 1) := by
    have heq : EqOn F_riv (fun u => 1 - q u) (Icc v_hat 1) := fun _ _ => by dsimp only [q]; ring
    exact (continuousOn_const.sub hq_cont).congr heq
  have hq_anti : AntitoneOn q (Icc v_hat 1) := fun x hx y hy hxy => by
    have hx' := hsym (rivalIdx M) (rivalIdx_ne_zero M) x ⟨hρa.le.trans (hv_hat.1.trans hx.1), hx.2⟩
    have hy' := hsym (rivalIdx M) (rivalIdx_ne_zero M) y ⟨hρa.le.trans (hv_hat.1.trans hy.1), hy.2⟩
    dsimp only [q, F_riv, F1]; rw [← hx', ← hy']
    linarith [vs_effDist_monotoneOn B.θ (rivalIdx M) hx.2 hy.2 hxy]
  have hq_one : q 1 = 0 := by
    dsimp only [q, F_riv, F1]; rw [← hsym (rivalIdx M) (rivalIdx_ne_zero M) 1 ⟨hρ1, le_rfl⟩, vs_effDist_one, sub_self]
  have hvOfQ_spec : ∀ {qval : ℝ}, qval ∈ Icc (0 : ℝ) q0 → vOfQ qval ∈ Icc v_hat 1 ∧ q (vOfQ qval) = qval := by
    intro qval hqv
    let S := {v ∈ Icc v_hat 1 | q v ≤ qval}
    have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr hv_hat.2, by rw [hq_one]; exact hqv.1⟩
    have hS_bdd : BddBelow S := ⟨v_hat, fun v hv => hv.1.1⟩
    have hS_cl : IsClosed S := hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hmem : vOfQ qval ∈ S := by rw [← hS_cl.closure_eq]; exact csInf_mem_closure hS_ne hS_bdd
    refine ⟨hmem.1, le_antisymm hmem.2 ?_⟩
    by_contra hlt; push Not at hlt
    have hv_gt : v_hat < vOfQ qval := lt_of_le_of_ne hmem.1.1 (fun h => by
      rw [← h] at hlt; exact not_le.mpr hlt hqv.2)
    have hnhds := (hq_cont (vOfQ qval) hmem.1).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    let w := max v_hat (vOfQ qval - δ / 2)
    have hw_lt : w < vOfQ qval := max_lt hv_gt (by linarith)
    have hw_mem : w ∈ Metric.ball (vOfQ qval) δ ∩ Icc v_hat 1 := by
      refine ⟨?_, ⟨le_max_left _ _, hw_lt.le.trans hmem.1.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt)]
      linarith [le_max_right v_hat (vOfQ qval - δ / 2)]
    exact not_lt.mpr (csInf_le hS_bdd ⟨hw_mem.2, (hδ hw_mem).le⟩) hw_lt
  have hv_anti : AntitoneOn vOfQ (Icc (0 : ℝ) q0) := fun q₁ hq₁ q₂ hq₂ hle =>
    csInf_le (s := {w ∈ Icc v_hat 1 | q w ≤ q₂}) ⟨v_hat, fun w hw => hw.1.1⟩
      ⟨(hvOfQ_spec hq₁).1, (hvOfQ_spec hq₁).2.le.trans hle⟩
  have ht_mono : MonotoneOn t (Icc (0 : ℝ) q0) := fun q₁ hq₁ q₂ hq₂ hle => by
    have h1 := hvOfQ_spec hq₁; have h2 := hvOfQ_spec hq₂
    dsimp only [t, T, F1]
    linarith [vs_effDist_monotoneOn B.θ 0 h2.1.2 h1.1.2 (hv_anti hq₁ hq₂ hle)]
  have ht_bounds : ∀ qval ∈ Icc (0 : ℝ) q0, 0 ≤ t qval ∧ t qval ≤ t0 := fun qval hqv => by
    have h := hvOfQ_spec hqv
    have hF := effDist_mem_Icc M B.θ 0 h.1.2
    dsimp only [t, t0, T, F1]
    exact ⟨by linarith [hF.2], by linarith [vs_effDist_monotoneOn B.θ 0 M.ha1.le h.1.2 (hv_hat.1.trans h.1.1)]⟩
  -- Change-of-variables helper on `[v, 1]` using `map_antitone_primitive`
  have hint_comp_q : ∀ {v : ℝ} (hv : v ∈ Icc v_hat 1) {Φ : ℝ → ℝ → ℝ → ℝ},
      AEStronglyMeasurable (fun u => Φ (vOfQ u) (t u) u) (volume.restrict (Icc (0 : ℝ) (q v))) →
      ∫ s in v..1, Φ s (T s) (q s) * w_riv s = ∫ u in (0 : ℝ)..(q v), Φ (vOfQ u) (t u) u := by
    intro v hv Φ hΦ_meas
    have hv_a : v ∈ Icc M.a 1 := ⟨hv_hat.1.trans hv.1, hv.2⟩
    have hw_int : IntegrableOn w_riv (Icc v 1) := hwriv_int.mono_set (Icc_subset_Icc_left hv_a.1)
    have hw_nn : ∀ s ∈ Icc v 1, 0 ≤ w_riv s := fun s hs => hwriv_nn s ⟨hv_a.1.trans hs.1, hs.2⟩
    have hqv_eq : q v = ∫ u in v..1, w_riv u := hq_eq_int v hv_a
    let g : ℝ → ℝ := fun u => Φ (vOfQ u) (t u) u
    have hchg := integral_comp_antitone_primitive hv.2 hw_int hw_nn (by rwa [← hqv_eq])
    rw [← hqv_eq] at hchg; rw [← hchg]
    let μ := (volume.restrict (Icc v 1)).withDensity (fun s => ENNReal.ofReal (w_riv s))
    let q_prim : ℝ → ℝ := fun s => ∫ u in s..1, w_riv u
    have hmap : Measure.map q_prim μ = volume.restrict (Icc (0 : ℝ) (q v)) := by
      rw [hqv_eq]; exact map_antitone_primitive hv.2 hw_int hw_nn
    let U : Set ℝ := {c : ℝ | ∃ v₁ v₂, v₁ ∈ Icc v_hat 1 ∧ v₂ ∈ Icc v_hat 1 ∧ v₁ < v₂ ∧ q v₁ = c ∧ q v₂ = c}
    have hU_count : U.Countable := hq_anti.countable_setOfPred_two_preimages
    have hU_meas : MeasurableSet U := hU_count.measurableSet
    have hU_vol0 : volume U = 0 := hU_count.measure_zero volume
    have hq_prim_eq : ∀ s ∈ Icc v 1, q_prim s = q s := fun s hs =>
      (hq_eq_int s ⟨hv_a.1.trans hs.1, hs.2⟩).symm
    have hq_ae_vol : AEMeasurable q_prim (volume.restrict (Icc v 1)) := by
      have hw_uIcc : IntegrableOn w_riv (uIcc v 1) volume := by rwa [uIcc_of_le hv.2]
      have hcont := intervalIntegral.continuousOn_primitive_interval_left hw_uIcc
      rw [uIcc_of_le hv.2] at hcont
      exact hcont.aemeasurable measurableSet_Icc
    have hpre_null : μ (q_prim ⁻¹' U) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hq_ae_vol.mono_ac (withDensity_absolutelyContinuous _ _)) hU_meas,
        hmap, Measure.restrict_apply hU_meas]
      exact measure_mono_null inter_subset_left hU_vol0
    have hzero_on_pre : ∫⁻ s in Icc v 1, (q_prim ⁻¹' U).indicator (fun s => ENNReal.ofReal (w_riv s)) s = 0 := by
      have hμ_eq : ∫⁻ s in q_prim ⁻¹' U, ENNReal.ofReal (w_riv s) ∂(volume.restrict (Icc v 1)) = 0 := by
        rwa [← withDensity_apply' _ (q_prim ⁻¹' U)]
      rwa [← lintegral_indicator₀ (hq_ae_vol.nullMeasurable hU_meas)] at hμ_eq
    have hae_ind : ∀ᵐ s ∂(volume.restrict (Icc v 1)),
        (q_prim ⁻¹' U).indicator (fun s => ENNReal.ofReal (w_riv s)) s = 0 :=
      (lintegral_eq_zero_iff' ((hw_int.aemeasurable.ennreal_ofReal).indicator₀
        (hq_ae_vol.nullMeasurable hU_meas))).mp hzero_on_pre
    have hae_eq : ∀ᵐ s ∂(volume.restrict (Icc v 1)),
        Φ s (T s) (q s) * w_riv s = g (q_prim s) * w_riv s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ind] with s hs hind
      have hqs : q_prim s = q s := hq_prim_eq s hs
      by_cases hU : q_prim s ∈ U
      · rw [Set.indicator_of_mem (show s ∈ q_prim ⁻¹' U from hU)] at hind
        have hw0 : w_riv s = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hind) (hw_nn s hs)
        simp [hw0]
      · have hs_vh : s ∈ Icc v_hat 1 := ⟨hv.1.trans hs.1, hs.2⟩
        have hqs_mem : q s ∈ Icc (0 : ℝ) q0 :=
          ⟨by rw [← hq_one]; exact hq_anti hs_vh (right_mem_Icc.mpr hv_hat.2) hs_vh.2,
           hq_anti (left_mem_Icc.mpr hv_hat.2) hs_vh hs_vh.1⟩
        have hv_spec := hvOfQ_spec hqs_mem
        have hv_le : vOfQ (q s) ≤ s :=
          csInf_le (s := {u ∈ Icc v_hat 1 | q u ≤ q s}) ⟨v_hat, fun u hu => hu.1.1⟩ ⟨hs_vh, le_rfl⟩
        have hv_eq : vOfQ (q s) = s := by
          rcases eq_or_lt_of_le hv_le with heq | hlt
          · exact heq
          · exfalso; apply hU; rw [hqs]; exact ⟨vOfQ (q s), s, hv_spec.1, hs_vh, hlt, hv_spec.2, rfl⟩
        simp only [g, t, hqs, hv_eq]
    rw [intervalIntegral.integral_of_le hv.2, intervalIntegral.integral_of_le hv.2,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae hae_eq
  -- Chain rule for `F_riv^(n - 1)` on `[v₀, v₁] ⊆ [v_hat, 1]`
  have hFriv_pow_sub : ∀ {v₀ v₁ : ℝ}, v₀ ∈ Icc v_hat 1 → v₁ ∈ Icc v_hat 1 → v₀ ≤ v₁ →
      ((M.n : ℝ) - 1) * ∫ u in v₀..v₁, (F_riv u) ^ (M.n - 2) * w_riv u =
        (F_riv v₁) ^ (M.n - 1) - (F_riv v₀) ^ (M.n - 1) := by
    intro v₀ v₁ hv₀ hv₁ hle
    have hv₀_a : v₀ ∈ Icc M.a 1 := ⟨hv_hat.1.trans hv₀.1, hv₀.2⟩
    have hv₁_a : v₁ ∈ Icc M.a 1 := ⟨hv_hat.1.trans hv₁.1, hv₁.2⟩
    have hw_int : IntegrableOn w_riv (Icc v₀ v₁) := hwriv_int.mono_set (Icc_subset_Icc hv₀_a.1 hv₁.2)
    have hw_nn : ∀ u ∈ Icc v₀ v₁, 0 ≤ w_riv u := fun u hu => hwriv_nn u ⟨hv₀_a.1.trans hu.1, hu.2.trans hv₁.2⟩
    have hch := pow_sub_pow_eq_integral_antitone (c := F_riv v₁) hle (M.n - 2) hw_int hw_nn
    have hn_eq1 : M.n - 2 + 1 = M.n - 1 := by have := M.hn; omega
    have hn_cast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
    rw [hn_eq1, hn_cast] at hch
    have hshift : ∀ u ∈ Icc v₀ v₁, F_riv v₁ - ∫ s in u..v₁, w_riv s = F_riv u := by
      intro u hu
      have hu_a : u ∈ Icc M.a 1 := ⟨hv₀_a.1.trans hu.1, hu.2.trans hv₁.2⟩
      have hqu := hq_eq_int u hu_a
      have hqv1 := hq_eq_int v₁ hv₁_a
      have hw_ivl := (intervalIntegrable_iff_integrableOn_Icc_of_le M.ha1.le).mpr hwriv_int
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hw_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hu_a.1 hu_a.2) (mem_uIcc_of_le hv₁_a.1 hv₁_a.2)))
        (hw_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hv₁_a.1 hv₁_a.2) right_mem_uIcc))
      dsimp only [q] at hqu hqv1; linarith
    have hcongr : ∫ u in v₀..v₁, (F_riv v₁ - ∫ s in u..v₁, w_riv s) ^ (M.n - 2) * w_riv u =
        ∫ u in v₀..v₁, (F_riv u) ^ (M.n - 2) * w_riv u := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc (fun u hu => by rw [hshift u hu])
    rwa [hcongr, hshift v₀ (left_mem_Icc.mpr hle)] at hch
  -- Step A: Border's integral identity on `[v, 1] ⊆ [v_hat, 1]`
  have hborder_id : ∀ {v : ℝ}, v ∈ Icc v_hat 1 →
      ∫ u in v..1, (F_riv u) ^ (M.n - 1) * w1 u =
        excessSupply M t (q v) + h_n M.n (q v) + (T v - q v) * (1 - q v) ^ (M.n - 1) := by
    intro v hv
    have hv_a : v ∈ Icc M.a 1 := ⟨hv_hat.1.trans hv.1, hv.2⟩
    let g : ℝ → ℝ := fun s => ((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2) * w_riv s
    have hw1_v : IntegrableOn w1 (Icc v 1) := hw1_int.mono_set (Icc_subset_Icc_left hv_a.1)
    have hwriv_v : IntegrableOn w_riv (Icc v 1) := hwriv_int.mono_set (Icc_subset_Icc_left hv_a.1)
    have hg_int : IntegrableOn g (Icc v 1) := by
      have hcont : ContinuousOn (fun s => ((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2)) (Icc v 1) :=
        continuousOn_const.mul ((hFriv_cont.mono (Icc_subset_Icc_left hv.1)).pow _)
      have hivl := ((intervalIntegrable_iff_integrableOn_Icc_of_le hv.2).mpr hwriv_v).continuousOn_mul
        (by rwa [uIcc_of_le hv.2])
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hv.2).mp hivl
    have hFpow_exp : ∀ u ∈ Icc v 1, (F_riv u) ^ (M.n - 1) = (F_riv v) ^ (M.n - 1) + ∫ s in v..u, g s := by
      intro u hu
      have h := hFriv_pow_sub hv ⟨hv.1.trans hu.1, hu.2⟩ hu.1
      rw [← intervalIntegral.integral_const_mul] at h
      have heq : ∫ s in v..u, ((M.n : ℝ) - 1) * ((F_riv s) ^ (M.n - 2) * w_riv s) = ∫ s in v..u, g s := by
        congr 1; ext s; simp [g, mul_assoc]
      rw [heq] at h; linarith
    have hpart : ∫ u in v..1, (F_riv u) ^ (M.n - 1) * w1 u =
        (F_riv v) ^ (M.n - 1) * T v + ∫ s in v..1, g s * T s := by
      have hcongr : ∫ u in v..1, (F_riv u) ^ (M.n - 1) * w1 u =
          ∫ u in v..1, ((F_riv v) ^ (M.n - 1) * w1 u + (∫ s in v..u, g s) * w1 u) := by
        rw [intervalIntegral.integral_of_le hv.2, intervalIntegral.integral_of_le hv.2,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_congr_fun measurableSet_Icc (fun u hu => by rw [hFpow_exp u hu, add_mul])
      have hint1 : IntervalIntegrable (fun u => (F_riv v) ^ (M.n - 1) * w1 u) volume v 1 :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hv.2).mpr hw1_v).const_mul _
      have hint2 : IntervalIntegrable (fun u => (∫ s in v..u, g s) * w1 u) volume v 1 := by
        have hprim_cont : ContinuousOn (fun u => ∫ s in v..u, g s) (uIcc v 1) :=
          intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hv.2])
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hv.2).mpr hw1_v).continuousOn_mul hprim_cont
      rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        integral_integral_mul_swap hv.2 hg_int hw1_v]
      have hT_eq : ∀ s, ∫ u in s..1, w1 u = T s := fun _ => by dsimp only [T, F1, effDist, w1]; ring
      simp_rw [hT_eq]
    have hqv_mem : q v ∈ Icc (0 : ℝ) q0 :=
      ⟨by rw [← hq_one]; exact hq_anti hv (right_mem_Icc.mpr hv_hat.2) hv.2,
       hq_anti (left_mem_Icc.mpr hv_hat.2) hv hv.1⟩
    have hchg : ∫ s in v..1, g s * T s = ((M.n : ℝ) - 1) * ∫ u in (0 : ℝ)..(q v), t u * (1 - u) ^ (M.n - 2) := by
      let Φ : ℝ → ℝ → ℝ → ℝ := fun _ Tval qval => ((M.n : ℝ) - 1) * (Tval * (1 - qval) ^ (M.n - 2))
      have hΦ_meas : AEStronglyMeasurable (fun u => Φ (vOfQ u) (t u) u) (volume.restrict (Icc (0 : ℝ) (q v))) := by
        have ht_int : IntervalIntegrable t volume 0 (q v) :=
          ((ht_mono.mono (Icc_subset_Icc_right hqv_mem.2)).mono (by rw [uIcc_of_le hqv_mem.1])).intervalIntegrable
        have ht_m : AEStronglyMeasurable t (volume.restrict (Icc (0 : ℝ) (q v))) :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hqv_mem.1).mp ht_int).aestronglyMeasurable
        exact (ht_m.mul (Continuous.aestronglyMeasurable (by fun_prop))).const_mul _
      have hlhs : ∫ s in v..1, g s * T s = ∫ s in v..1, Φ s (T s) (q s) * w_riv s := by
        congr 1; ext s; simp only [Φ, g, q, sub_sub_cancel]; ring
      rw [hlhs, hint_comp_q hv hΦ_meas]
      simp only [Φ, intervalIntegral.integral_const_mul]
    rw [hpart, hchg]
    have hu_pow := integral_u_mul_one_sub_pow M.hn (q v)
    have ht_int : IntervalIntegrable (fun u => t u * (1 - u) ^ (M.n - 2)) volume 0 (q v) :=
      (((ht_mono.mono (Icc_subset_Icc_right hqv_mem.2)).mono (by rw [uIcc_of_le hqv_mem.1])).intervalIntegrable).mul_continuousOn
        (Continuous.continuousOn (by fun_prop))
    have hu_int : IntervalIntegrable (fun u => u * (1 - u) ^ (M.n - 2)) volume 0 (q v) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (q v)
    have hexcess : excessSupply M t (q v) =
        (((M.n : ℝ) - 1) * ∫ u in (0 : ℝ)..(q v), t u * (1 - u) ^ (M.n - 2)) -
        (((M.n : ℝ) - 1) * ∫ u in (0 : ℝ)..(q v), u * (1 - u) ^ (M.n - 2)) := by
      unfold excessSupply; rw [← mul_sub, ← intervalIntegral.integral_sub ht_int hu_int]
      congr 1; congr 1; ext u; ring
    have h1q : 1 - q v = F_riv v := by dsimp only [q]; ring
    rw [hexcess, hu_pow, h1q]; ring
  -- Step B: `BorderFeasible M q0 t`
  have hborder_q : BorderFeasible M q0 t := by
    intro qval hqv
    have hv_spec := hvOfQ_spec hqv
    have hv := hv_spec.1
    have hv_a : vOfQ qval ∈ Icc M.a 1 := ⟨hv_hat.1.trans hv.1, hv.2⟩
    have hid := hborder_id hv
    rw [hv_spec.2] at hid
    have heq_alloc : ∫ u in (vOfQ qval)..1, (F_riv u) ^ (M.n - 1) * w1 u =
        ∫ u in (vOfQ qval)..1, B.x1 u * w1 u := by
      rw [intervalIntegral.integral_of_le hv.2, intervalIntegral.integral_of_le hv.2,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      change ∀ᵐ u ∂(volume.restrict (Icc (vOfQ qval) 1)), (F_riv u) ^ (M.n - 1) * w1 u = B.x1 u * w1 u
      have habove_ae := (ae_restrict_iff' measurableSet_Icc).mp habove
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [habove_ae] with u hu hmem
      rcases eq_or_lt_of_le (B.θ.hnonneg 0 u) with h0 | hpos
      · simp [w1, ← h0]
      · rw [(hu ⟨hv.1.trans hmem.1, hmem.2⟩ hpos).2]
    have hble : ∫ u in (vOfQ qval)..1, B.x1 u * w1 u ≤ h_n M.n (T (vOfQ qval)) :=
      hborder_x1 (vOfQ qval) hv_a
    have hTv_mem : T (vOfQ qval) ∈ Icc (0 : ℝ) 1 := by
      have hF := effDist_mem_Icc M B.θ 0 hv.2
      dsimp only [T, F1]; exact ⟨by linarith [hF.2], by linarith [hF.1]⟩
    have hconc := h_n_sub_le_tangent M.hn hTv_mem ⟨hqv.1, hqv.2.trans hq0_mem.2⟩
    have hE_nonpos : excessSupply M t qval ≤ 0 := by linarith
    unfold excessSupply at hE_nonpos
    exact nonpos_of_mul_nonpos_right hE_nonpos M.n_sub_one_pos_real
  -- Step C: Rent bounds `0 ≤ ℓ` and `M.n * M.a * (E(q0) + η) ≤ ℓ`
  have hx1_le_c0 : ∀ v ∈ Ico M.a v_hat, B.x1 v ≤ (1 - q0) ^ (M.n - 1) := by
    intro v hv
    rcases eq_or_lt_of_le hv_hat.2 with hvhat1 | hvhat_lt1
    · have hq0_0 : q0 = 0 := by dsimp only [q0]; rw [hvhat1, hq_one]
      rw [hq0_0, sub_zero, one_pow]
      exact (B.x1_mem_Icc v).2
    · by_contra hgt; push Not at hgt
      have hσ_v : 0 < B.sigma ρ hρ0 hρ1 v := hpos_ico v hv
      have hσ_vh : B.sigma ρ hρ0 hρ1 v_hat ≤ 0 := hσ_le_vh hvhat_lt1
      have hdiff_s1 : B.s1 v_hat - B.s1 v = ∫ u in v..v_hat, B.x1 u := B.s1_eq_integral_x1 v v_hat
      have hdiff_sriv : srivOf M ρ hρ0 hρ1 F1 v_hat - srivOf M ρ hρ0 hρ1 F1 v =
          (v_hat - v) * (1 - q0) ^ (M.n - 1) := by
        rw [B.srivOf_sub hρ0 hρ1 hSR ⟨hρa.le.trans hv.1, hv.2.le.trans hv_hat.2⟩
          ⟨hρa.le.trans hv_hat.1, hv_hat.2⟩]
        have hcongr : ∫ u in v..v_hat, (F_riv u) ^ (M.n - 1) = ∫ _ in v..v_hat, (1 - q0) ^ (M.n - 1) := by
          apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le hv.2.le] at hu
          dsimp only; rw [hFriv_const_below u ⟨hρa.le.trans (hv.1.trans hu.1), hu.2⟩]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      have hint_ge : (v_hat - v) * B.x1 v ≤ ∫ u in v..v_hat, B.x1 u := by
        have h1 : ∫ _ in v..v_hat, B.x1 v ≤ ∫ u in v..v_hat, B.x1 u :=
          intervalIntegral.integral_mono_on hv.2.le intervalIntegrable_const
            ((B.x1_mono.monotoneOn (uIcc v v_hat)).intervalIntegrable) (fun u hu => B.x1_mono hu.1)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
      have hσ_inc : 0 < B.sigma ρ hρ0 hρ1 v_hat - B.sigma ρ hρ0 hρ1 v := by
        unfold sigma; nlinarith [sub_pos.mpr hv.2]
      linarith
  have hrent_id : ∀ v ∈ Ico M.a v_hat,
      ρ * (1 - q0) ^ (M.n - 1) - (v * B.x1 v - B.s1 v) =
        B.sigma ρ hρ0 hρ1 v_hat + v * ((1 - q0) ^ (M.n - 1) - B.x1 v) +
          ∫ u in v..v_hat, ((1 - q0) ^ (M.n - 1) - B.x1 u) := by
    intro v hv
    have hs1_sub : B.s1 v_hat - B.s1 v = ∫ u in v..v_hat, B.x1 u := B.s1_eq_integral_x1 v v_hat
    have hint_sub : ∫ u in v..v_hat, ((1 - q0) ^ (M.n - 1) - B.x1 u) =
        (v_hat - v) * (1 - q0) ^ (M.n - 1) - ∫ u in v..v_hat, B.x1 u := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((B.x1_mono.monotoneOn (uIcc v v_hat)).intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul]
    unfold sigma
    rw [hsriv_vhat, hint_sub]
    linarith
  have hσ_vh_nn : M.a < v_hat → 0 ≤ B.sigma ρ hρ0 hρ1 v_hat := by
    intro hlt
    have hcl : v_hat ∈ closure (Ioo M.a v_hat) := by rw [closure_Ioo hlt.ne]; exact right_mem_Icc.mpr hlt.le
    have : (𝓝[Ioo M.a v_hat] v_hat).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hcont := (B.sigma_continuousOn hρ0 hρ1 hSR).mono (Icc_subset_Icc M.ha0 hv_hat.2)
    have htend : Tendsto (B.sigma ρ hρ0 hρ1) (𝓝[Ioo M.a v_hat] v_hat) (𝓝 (B.sigma ρ hρ0 hρ1 v_hat)) :=
      (hcont v_hat (right_mem_Icc.mpr hlt.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => (hpos_ico u ⟨hu.1.le, hu.2⟩).le)
  have hT_diff : t0 - T v_hat = ∫ v in M.a..v_hat, w1 v := by
    have hw_ivl := (intervalIntegrable_iff_integrableOn_Icc_of_le M.ha1.le).mpr hw1_int
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (hw_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2)))
      (hw_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2) right_mem_uIcc))
    dsimp only [t0, T, F1, effDist, w1] at hs ⊢; linarith
  have hw_vh : IntervalIntegrable w1 volume M.a v_hat :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hv_hat.1).mpr
      (hw1_int.mono_set (Icc_subset_Icc_right hv_hat.2))
  have hx1_w1_int_full : IntervalIntegrable (fun v => B.x1 v * w1 v) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le M.ha1.le]
    refine hw1_int.mono' (B.x1_mono.measurable.aestronglyMeasurable.mul hw1_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hx := B.x1_mem_Icc v; have hw := hw1_nn v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hw)]; nlinarith [hx.2]
  have hpay_x1_int_full : IntervalIntegrable (fun v => (v * B.x1 v - B.s1 v) * w1 v) volume M.a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le M.ha1.le]
    have hbdd_s1 : ∃ C : ℝ, ∀ v ∈ Icc M.a 1, |B.s1 v| ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image B.s1_continuous.continuousOn.abs
      exact ⟨C, fun v hv => hC ⟨v, hv, rfl⟩⟩
    obtain ⟨Cs, hCs⟩ := hbdd_s1
    have hmeas_p : AEStronglyMeasurable (fun v => v * B.x1 v - B.s1 v) (volume.restrict (Icc M.a 1)) :=
      ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).mul
        B.x1_mono.measurable.aestronglyMeasurable).sub B.s1_continuous.aestronglyMeasurable
    refine (hw1_int.const_mul (1 + |Cs|)).mono' (hmeas_p.mul hw1_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hx := B.x1_mem_Icc v; have hw := hw1_nn v hv
    have hs := hCs v hv
    have hp : |v * B.x1 v - B.s1 v| ≤ 1 + |Cs| := by
      calc |v * B.x1 v - B.s1 v| ≤ |v * B.x1 v| + |B.s1 v| := abs_sub _ _
        _ = v * B.x1 v + |B.s1 v| := by rw [abs_of_nonneg (mul_nonneg (M.ha0.trans hv.1) hx.1)]
        _ ≤ 1 * 1 + |Cs| := add_le_add (mul_le_mul hv.2 hx.2 hx.1 zero_le_one) (hs.trans (le_abs_self Cs))
        _ = 1 + |Cs| := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right hp hw
  have hpay_vh : IntervalIntegrable (fun v => (v * B.x1 v - B.s1 v) * w1 v) volume M.a v_hat :=
    hpay_x1_int_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2))
  have hℓ_eq : ℓ = (M.n : ℝ) * ∫ v in M.a..v_hat,
      (ρ * (1 - q0) ^ (M.n - 1) - (v * B.x1 v - B.s1 v)) * w1 v := by
    dsimp only [ℓ]
    rw [hT_diff,
      show (M.n : ℝ) * ρ * (1 - q0) ^ (M.n - 1) * (∫ v in M.a..v_hat, w1 v) -
          (M.n : ℝ) * ∫ v in M.a..v_hat, (v * B.x1 v - B.s1 v) * w1 v =
        (M.n : ℝ) * ((ρ * (1 - q0) ^ (M.n - 1)) * (∫ v in M.a..v_hat, w1 v) -
          ∫ v in M.a..v_hat, (v * B.x1 v - B.s1 v) * w1 v) by ring,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hw_vh.const_mul _) hpay_vh]
    congr 1; apply intervalIntegral.integral_congr; intro v _; ring
  have hδ_int : IntervalIntegrable (fun v => ((1 - q0) ^ (M.n - 1) - B.x1 v) * w1 v) volume M.a v_hat := by
    have heq : (fun v => ((1 - q0) ^ (M.n - 1) - B.x1 v) * w1 v) =
        fun v => (1 - q0) ^ (M.n - 1) * w1 v - B.x1 v * w1 v := by ext v; ring
    rw [heq]
    exact (hw_vh.const_mul _).sub
      (hx1_w1_int_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2)))
  have hℓ_nonneg : 0 ≤ ℓ := by
    rw [hℓ_eq]
    refine mul_nonneg M.n_pos_real.le ?_
    rw [intervalIntegral.integral_of_le hv_hat.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo (fun v hv => ?_)
    have hid := hrent_id v ⟨hv.1.le, hv.2⟩
    have hσnn := hσ_vh_nn (hv.1.trans hv.2)
    have hδnn : 0 ≤ (1 - q0) ^ (M.n - 1) - B.x1 v := sub_nonneg.mpr (hx1_le_c0 v ⟨hv.1.le, hv.2⟩)
    have hint_nn : 0 ≤ ∫ u in v..v_hat, ((1 - q0) ^ (M.n - 1) - B.x1 u) := by
      rw [intervalIntegral.integral_of_le hv.2.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo (fun u hu => sub_nonneg.mpr (hx1_le_c0 u ⟨hv.1.le.trans hu.1.le, hu.2⟩))
    exact mul_nonneg (by nlinarith [M.ha0, hv.1]) (hw1_nn v ⟨hv.1.le, hv.2.le.trans hv_hat.2⟩)
  have hE_eta_le : excessSupply M t q0 + cm_convexityGap M.n q0 t0 ≤
      ∫ v in M.a..v_hat, ((1 - q0) ^ (M.n - 1) - B.x1 v) * w1 v := by
    have hba := hborder_x1 M.a (left_mem_Icc.mpr M.ha1.le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hx1_w1_int_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2)))
      (hx1_w1_int_full.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2) right_mem_uIcc))
    have habove_eq : ∫ u in v_hat..1, B.x1 u * w1 u =
        excessSupply M t q0 + h_n M.n q0 + (T v_hat - q0) * (1 - q0) ^ (M.n - 1) := by
      have heq : ∫ u in v_hat..1, B.x1 u * w1 u = ∫ u in v_hat..1, (F_riv u) ^ (M.n - 1) * w1 u := by
        rw [intervalIntegral.integral_of_le hv_hat.2, intervalIntegral.integral_of_le hv_hat.2,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [habove] with u hu
        rcases eq_or_lt_of_le (B.θ.hnonneg 0 u) with h0 | hpos
        · simp [w1, ← h0]
        · rw [(hu hpos).2]
      rw [heq]; exact hborder_id (left_mem_Icc.mpr hv_hat.2)
    have hδ_eval : ∫ v in M.a..v_hat, ((1 - q0) ^ (M.n - 1) - B.x1 v) * w1 v =
        (1 - q0) ^ (M.n - 1) * (t0 - T v_hat) - ∫ v in M.a..v_hat, B.x1 v * w1 v := by
      have heq : (fun v => ((1 - q0) ^ (M.n - 1) - B.x1 v) * w1 v) =
          fun v => (1 - q0) ^ (M.n - 1) * w1 v - B.x1 v * w1 v := by ext v; ring
      rw [heq, intervalIntegral.integral_sub (hw_vh.const_mul _)
        (hx1_w1_int_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2))),
        intervalIntegral.integral_const_mul, ← hT_diff]
    have hgap_eq : cm_convexityGap M.n q0 t0 = h_n M.n q0 - h_n M.n t0 + (1 - q0) ^ (M.n - 1) * (t0 - q0) := rfl
    rw [hgap_eq, hδ_eval]
    change ∫ u in M.a..1, B.x1 u * w1 u ≤ h_n M.n t0 at hba
    linarith
  have hrent_bound : (M.n : ℝ) * M.a * (excessSupply M t q0 + cm_convexityGap M.n q0 t0) ≤ ℓ := by
    have hstep1 : (M.n : ℝ) * M.a * (excessSupply M t q0 + cm_convexityGap M.n q0 t0) ≤
        (M.n : ℝ) * M.a * ∫ v in M.a..v_hat, ((1 - q0) ^ (M.n - 1) - B.x1 v) * w1 v :=
      mul_le_mul_of_nonneg_left hE_eta_le (mul_nonneg M.n_pos_real.le M.ha0)
    refine hstep1.trans ?_
    rw [mul_assoc, ← intervalIntegral.integral_const_mul, hℓ_eq]
    refine mul_le_mul_of_nonneg_left ?_ M.n_pos_real.le
    rw [intervalIntegral.integral_of_le hv_hat.1, intervalIntegral.integral_of_le hv_hat.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_hat.1).mp (hδ_int.const_mul M.a))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv_hat.1).mp
        (((hw_vh.const_mul (ρ * (1 - q0) ^ (M.n - 1))).sub hpay_vh).congr (fun v _ => by ring)))
      measurableSet_Ioo (fun v hv => ?_)
    have hid := hrent_id v ⟨hv.1.le, hv.2⟩
    have hσnn := hσ_vh_nn (hv.1.trans hv.2)
    have hδnn : 0 ≤ (1 - q0) ^ (M.n - 1) - B.x1 v := sub_nonneg.mpr (hx1_le_c0 v ⟨hv.1.le, hv.2⟩)
    have hint_nn : 0 ≤ ∫ u in v..v_hat, ((1 - q0) ^ (M.n - 1) - B.x1 u) := by
      rw [intervalIntegral.integral_of_le hv.2.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo (fun u hu => sub_nonneg.mpr (hx1_le_c0 u ⟨hv.1.le.trans hu.1.le, hu.2⟩))
    have hpt : M.a * ((1 - q0) ^ (M.n - 1) - B.x1 v) ≤ ρ * (1 - q0) ^ (M.n - 1) - (v * B.x1 v - B.s1 v) := by
      nlinarith [hv.1]
    have hw := hw1_nn v ⟨hv.1.le, hv.2.le.trans hv_hat.2⟩
    nlinarith
  -- Step D: Quantity-path revenue representation `B.sellerRev = pathRev M P.P ρ q0 t0 ℓ t`
  have hrev_path : B.sellerRev = pathRev M P.P ρ q0 t0 ℓ t := by
    -- D1: Stieltjes formula for rival-equivalent payment on `[v_hat, 1]`
    have hriv_stieltjes : ∀ {v : ℝ}, v ∈ Icc v_hat 1 →
        v * (F_riv v) ^ (M.n - 1) - srivOf M ρ hρ0 hρ1 F1 v =
          ρ * (1 - q0) ^ (M.n - 1) +
            ∫ s in v_hat..v, s * (((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2) * w_riv s) := by
      intro v hv
      let c0 := (1 - q0) ^ (M.n - 1)
      let g : ℝ → ℝ := fun s => ((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2) * w_riv s
      have hwriv_vh : IntegrableOn w_riv (Icc v_hat 1) := hwriv_int.mono_set (Icc_subset_Icc_left hv_hat.1)
      have hg_int_full : IntegrableOn g (Icc v_hat 1) := by
        have hcont : ContinuousOn (fun s => ((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2)) (Icc v_hat 1) :=
          continuousOn_const.mul (hFriv_cont.pow _)
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hv_hat.2).mp
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hv_hat.2).mpr hwriv_vh).continuousOn_mul
            (by rwa [uIcc_of_le hv_hat.2]))
      have hg_int : IntegrableOn g (Icc v_hat v) := hg_int_full.mono_set (Icc_subset_Icc_right hv.2)
      have hsriv_sp : srivOf M ρ hρ0 hρ1 F1 v = (v_hat - ρ) * c0 + ∫ u in v_hat..v, (F_riv u) ^ (M.n - 1) := by
        have h1 := B.srivOf_sub hρ0 hρ1 hSR ⟨hρa.le.trans hv_hat.1, hv_hat.2⟩ ⟨hρa.le.trans (hv_hat.1.trans hv.1), hv.2⟩
        linarith [hsriv_vhat]
      have hFriv_vh : F_riv v_hat = 1 - q0 := hFriv_const_below v_hat ⟨hρa.le.trans hv_hat.1, le_rfl⟩
      have hFpow_exp : ∀ u ∈ Icc v_hat v, (F_riv u) ^ (M.n - 1) = c0 + ∫ s in v_hat..u, g s := by
        intro u hu
        have h := hFriv_pow_sub (left_mem_Icc.mpr hv_hat.2) ⟨hu.1, hu.2.trans hv.2⟩ hu.1
        rw [hFriv_vh, ← intervalIntegral.integral_const_mul] at h
        have heq : ∫ s in v_hat..u, ((M.n : ℝ) - 1) * ((F_riv s) ^ (M.n - 2) * w_riv s) = ∫ s in v_hat..u, g s := by
          congr 1; ext s; simp [g, mul_assoc]
        rw [heq] at h; dsimp only [c0]; linarith
      have hint_Fpow : ∫ u in v_hat..v, (F_riv u) ^ (M.n - 1) =
          (v - v_hat) * c0 + v * ((F_riv v) ^ (M.n - 1) - c0) - ∫ s in v_hat..v, s * g s := by
        have hcongr : ∫ u in v_hat..v, (F_riv u) ^ (M.n - 1) =
            ∫ u in v_hat..v, (c0 + (∫ s in v_hat..u, g s) * (1 : ℝ)) := by
          rw [intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_of_le hv.1,
            ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
          exact setIntegral_congr_fun measurableSet_Icc (fun u hu => by rw [hFpow_exp u hu, mul_one])
        have hint_b : IntervalIntegrable (fun u => (∫ s in v_hat..u, g s) * (1 : ℝ)) volume v_hat v := by
          have hprim_cont : ContinuousOn (fun u => ∫ s in v_hat..u, g s) (uIcc v_hat v) :=
            intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hv.1])
          exact (hprim_cont.mul continuousOn_const).intervalIntegrable
        rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_b,
          intervalIntegral.integral_const, smul_eq_mul,
          integral_integral_mul_swap hv.1 hg_int
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))]
        have hinner : ∫ s in v_hat..v, g s * ∫ _ in s..v, (1 : ℝ) =
            v * (∫ s in v_hat..v, g s) - ∫ s in v_hat..v, s * g s := by
          have heq : (fun s => g s * ∫ _ in s..v, (1 : ℝ)) = fun s => v * g s - s * g s := by
            ext s; simp [mul_sub]; ring
          have hg_ivl : IntervalIntegrable g volume v_hat v :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hv.1).mpr hg_int
          have hsg_ivl : IntervalIntegrable (fun s => s * g s) volume v_hat v :=
            hg_ivl.continuousOn_mul (continuousOn_id (s := uIcc v_hat v))
          rw [heq, intervalIntegral.integral_sub (hg_ivl.const_mul v) hsg_ivl,
            intervalIntegral.integral_const_mul]
        have hgv : ∫ s in v_hat..v, g s = (F_riv v) ^ (M.n - 1) - c0 := by
          linarith [hFpow_exp v (right_mem_Icc.mpr hv.1)]
        rw [hinner, hgv]; ring
      rw [hsriv_sp, hint_Fpow]; dsimp only [c0, g]; ring
    -- D2: Bulow–Roberts quantile formula for rival-equivalent payment
    have hP_eq_vOfQ : ∀ u ∈ Icc (0 : ℝ) q0, P.P (t u + ((M.m : ℝ) - 1) * u) = vOfQ u := by
      intro u hu
      have hv_spec := hvOfQ_spec hu
      have hv_a : vOfQ u ∈ Icc M.a 1 := ⟨hv_hat.1.trans hv_spec.1.1, hv_spec.1.2⟩
      have hm := hmass (vOfQ u) hv_a
      rw [hv_spec.2] at hm
      dsimp only [t]; rw [hm, P.hP_left _ hv_a]
    have hriv_formula : ∀ {v : ℝ}, v ∈ Icc v_hat 1 →
        v * (F_riv v) ^ (M.n - 1) - srivOf M ρ hρ0 hρ1 F1 v =
          ρ * (1 - q0) ^ (M.n - 1) +
            ((M.n : ℝ) - 1) * ∫ u in (q v)..q0, P.P (t u + ((M.m : ℝ) - 1) * u) * (1 - u) ^ (M.n - 2) := by
      intro v hv
      rw [hriv_stieltjes hv]; congr 1
      let g : ℝ → ℝ := fun s => ((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2) * w_riv s
      have hwriv_vh : IntegrableOn w_riv (Icc v_hat 1) := hwriv_int.mono_set (Icc_subset_Icc_left hv_hat.1)
      have hsg_ivl : IntervalIntegrable (fun s => s * g s) volume v_hat 1 := by
        have hcont : ContinuousOn (fun s => s * (((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2))) (Icc v_hat 1) :=
          continuousOn_id.mul (continuousOn_const.mul (hFriv_cont.pow _))
        have hmul := ((intervalIntegrable_iff_integrableOn_Icc_of_le hv_hat.2).mpr hwriv_vh).continuousOn_mul
          (by rwa [uIcc_of_le hv_hat.2])
        exact hmul.congr (fun s _ => by simp only [g]; ring)
      have hsplit_s := intervalIntegral.integral_add_adjacent_intervals
        (hsg_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv.1 hv.2)))
        (hsg_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hv.1 hv.2) right_mem_uIcc))
      have hqv_mem : q v ∈ Icc (0 : ℝ) q0 :=
        ⟨by rw [← hq_one]; exact hq_anti hv (right_mem_Icc.mpr hv_hat.2) hv.2,
         hq_anti (left_mem_Icc.mpr hv_hat.2) hv hv.1⟩
      let Φ : ℝ → ℝ → ℝ → ℝ := fun s _ qval => ((M.n : ℝ) - 1) * (s * (1 - qval) ^ (M.n - 2))
      have hΦ_ivl : IntervalIntegrable (fun u => Φ (vOfQ u) (t u) u) volume 0 q0 :=
        (((hv_anti.mono (by rw [uIcc_of_le hq0_mem.1])).intervalIntegrable).mul_continuousOn
          (Continuous.continuousOn (by fun_prop : Continuous (fun u : ℝ => (1 - u) ^ (M.n - 2))))).const_mul _
      have hΦ_meas_full : AEStronglyMeasurable (fun u => Φ (vOfQ u) (t u) u) (volume.restrict (Icc (0 : ℝ) q0)) :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hq0_mem.1).mp hΦ_ivl).aestronglyMeasurable
      have hΦ_meas_v : AEStronglyMeasurable (fun u => Φ (vOfQ u) (t u) u) (volume.restrict (Icc (0 : ℝ) (q v))) :=
        hΦ_meas_full.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hqv_mem.2) le_rfl)
      have hrew_sg : ∀ s, s * g s = Φ s (T s) (q s) * w_riv s := fun s => by
        simp only [Φ, g, q, sub_sub_cancel]; ring
      have hchg_vh : ∫ s in v_hat..1, s * g s = ∫ u in (0 : ℝ)..q0, Φ (vOfQ u) (t u) u := by
        rw [show ∫ s in v_hat..1, s * g s = ∫ s in v_hat..1, Φ s (T s) (q s) * w_riv s from
          by congr 1; ext s; exact hrew_sg s]
        exact hint_comp_q (left_mem_Icc.mpr hv_hat.2) hΦ_meas_full
      have hchg_v : ∫ s in v..1, s * g s = ∫ u in (0 : ℝ)..(q v), Φ (vOfQ u) (t u) u := by
        rw [show ∫ s in v..1, s * g s = ∫ s in v..1, Φ s (T s) (q s) * w_riv s from
          by congr 1; ext s; exact hrew_sg s]
        exact hint_comp_q hv hΦ_meas_v
      have hsplit_u := intervalIntegral.integral_add_adjacent_intervals
        (hΦ_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hqv_mem.1 hqv_mem.2)))
        (hΦ_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hqv_mem.1 hqv_mem.2) right_mem_uIcc))
      have htail_eq : ∫ s in v_hat..v, s * g s = ∫ u in (q v)..q0, Φ (vOfQ u) (t u) u := by linarith
      rw [show ∫ s in v_hat..v, s * (((M.n : ℝ) - 1) * (F_riv s) ^ (M.n - 2) * w_riv s) =
          ∫ s in v_hat..v, s * g s from rfl, htail_eq]
      simp only [Φ, intervalIntegral.integral_const_mul]; congr 1
      rw [intervalIntegral.integral_of_le hqv_mem.2, intervalIntegral.integral_of_le hqv_mem.2,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc (fun u hu => by rw [hP_eq_vOfQ u ⟨hqv_mem.1.trans hu.1, hu.2⟩])
    -- D3: Fubini swap on `[v_hat, 1] × [0, q0]`
    have hfubini : (M.n : ℝ) * ∫ v in v_hat..1, (v * (F_riv v) ^ (M.n - 1) - srivOf M ρ hρ0 hρ1 F1 v) * w1 v =
        (M.n : ℝ) * ρ * (1 - q0) ^ (M.n - 1) * T v_hat +
          ∫ u in (0 : ℝ)..q0, M.cournotRev P.P (t u) u * M.W u := by
      have hw1_vh : IntegrableOn w1 (Icc v_hat 1) := hw1_int.mono_set (Icc_subset_Icc_left hv_hat.1)
      let ψ : ℝ → ℝ := fun u => ((M.n : ℝ) - 1) * (P.P (t u + ((M.m : ℝ) - 1) * u) * (1 - u) ^ (M.n - 2))
      have hψ_int : IntegrableOn ψ (Icc (0 : ℝ) q0) := by
        have hmul : IntervalIntegrable (fun u => ((M.n : ℝ) - 1) * (vOfQ u * (1 - u) ^ (M.n - 2))) volume 0 q0 :=
          (((hv_anti.mono (by rw [uIcc_of_le hq0_mem.1])).intervalIntegrable).mul_continuousOn
            (Continuous.continuousOn (by fun_prop : Continuous (fun u : ℝ => (1 - u) ^ (M.n - 2))))).const_mul _
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hq0_mem.1).mp hmul).congr_fun
          (fun u hu => by dsimp only [ψ]; rw [hP_eq_vOfQ u hu]) measurableSet_Icc
      have hψ_ivl : IntervalIntegrable ψ volume 0 q0 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hq0_mem.1).mpr hψ_int
      have hsub : ∫ v in v_hat..1, (v * (F_riv v) ^ (M.n - 1) - srivOf M ρ hρ0 hρ1 F1 v) * w1 v =
          ρ * (1 - q0) ^ (M.n - 1) * T v_hat + ∫ v in v_hat..1, (∫ u in (q v)..q0, ψ u) * w1 v := by
        have hcongr : ∫ v in v_hat..1, (v * (F_riv v) ^ (M.n - 1) - srivOf M ρ hρ0 hρ1 F1 v) * w1 v =
            ∫ v in v_hat..1, (ρ * (1 - q0) ^ (M.n - 1) * w1 v + (∫ u in (q v)..q0, ψ u) * w1 v) := by
          rw [intervalIntegral.integral_of_le hv_hat.2, intervalIntegral.integral_of_le hv_hat.2,
            ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
          refine setIntegral_congr_fun measurableSet_Icc (fun v hv => ?_)
          rw [hriv_formula hv, add_mul, ← intervalIntegral.integral_const_mul]
        have hint1 : IntervalIntegrable (fun v => ρ * (1 - q0) ^ (M.n - 1) * w1 v) volume v_hat 1 :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hv_hat.2).mpr hw1_vh).const_mul _
        have hint2 : IntervalIntegrable (fun v => (∫ u in (q v)..q0, ψ u) * w1 v) volume v_hat 1 := by
          have hprim_cont : ContinuousOn (fun x => ∫ u in x..q0, ψ u) (Icc (0 : ℝ) q0) := by
            have h := intervalIntegral.continuousOn_primitive_interval_left (by rwa [uIcc_of_le hq0_mem.1])
            rwa [uIcc_of_le hq0_mem.1] at h
          have hq_maps : MapsTo q (Icc v_hat 1) (Icc (0 : ℝ) q0) := fun v hv =>
            ⟨by rw [← hq_one]; exact hq_anti hv (right_mem_Icc.mpr hv_hat.2) hv.2,
             hq_anti (left_mem_Icc.mpr hv_hat.2) hv hv.1⟩
          have hcomp_cont : ContinuousOn (fun v => ∫ u in (q v)..q0, ψ u) (uIcc v_hat 1) := by
            rw [uIcc_of_le hv_hat.2]; exact hprim_cont.comp hq_cont hq_maps
          exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hv_hat.2).mpr hw1_vh).continuousOn_mul hcomp_cont
        have hT_vh : ∫ v in v_hat..1, w1 v = T v_hat := by dsimp only [T, F1, effDist, w1]; ring
        rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hT_vh]
      let μ₁ := volume.restrict (Icc v_hat 1)
      let μ₂ := volume.restrict (Icc (0 : ℝ) q0)
      let q_ext : ℝ → ℝ := fun v => q (max v_hat (min 1 v))
      have hq_ext_cont : Continuous q_ext :=
        hq_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          (fun _ => ⟨le_max_left _ _, max_le hv_hat.2 (min_le_left _ _)⟩)
      have hq_ext_eq : ∀ v ∈ Icc v_hat 1, q_ext v = q v := fun v hv => by
        simp only [q_ext, min_eq_right hv.2, max_eq_right hv.1]
      let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | q_ext p.1 ≤ p.2}
      have hS_meas : MeasurableSet S :=
        (isClosed_le (hq_ext_cont.comp continuous_fst) continuous_snd).measurableSet
      let K : ℝ → ℝ → ℝ := fun v u => S.indicator (fun p : ℝ × ℝ => w1 p.1 * ψ p.2) (v, u)
      have hK_int : Integrable (Function.uncurry K) (μ₁.prod μ₂) := by
        have heq : Function.uncurry K = S.indicator (fun p : ℝ × ℝ => w1 p.1 * ψ p.2) := by ext ⟨v, u⟩; rfl
        rw [heq]; exact (hw1_vh.mul_prod hψ_int).indicator hS_meas
      have hswap := MeasureTheory.integral_integral_swap hK_int
      have hlhs : ∫ v in Icc v_hat 1, ∫ u in Icc (0 : ℝ) q0, K v u =
          ∫ v in v_hat..1, (∫ u in (q v)..q0, ψ u) * w1 v := by
        rw [intervalIntegral.integral_of_le hv_hat.2, ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc (fun v hv => ?_)
        have hqv_mem : q v ∈ Icc (0 : ℝ) q0 :=
          ⟨by rw [← hq_one]; exact hq_anti hv (right_mem_Icc.mpr hv_hat.2) hv.2,
           hq_anti (left_mem_Icc.mpr hv_hat.2) hv hv.1⟩
        have heq : (fun u => K v u) = (Ici (q v)).indicator (fun u => w1 v * ψ u) := by
          ext u; simp [K, S, Set.indicator, hq_ext_eq v hv]
        rw [heq, setIntegral_indicator measurableSet_Ici]
        have hinter : Icc (0 : ℝ) q0 ∩ Ici (q v) = Icc (q v) q0 := by
          ext u; simp only [mem_inter_iff, mem_Icc, mem_Ici]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hqv_mem.1.trans h1, h2⟩, h1⟩⟩
        rw [hinter, integral_const_mul, intervalIntegral.integral_of_le hqv_mem.2,
          integral_Icc_eq_integral_Ioc, mul_comm]
      have hrhs : ∫ u in Icc (0 : ℝ) q0, ∫ v in Icc v_hat 1, K v u = ∫ u in (0 : ℝ)..q0, t u * ψ u := by
        rw [intervalIntegral.integral_of_le hq0_mem.1, ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
        have hv_spec := hvOfQ_spec hu
        have heq : (fun v => K v u) = (q_ext ⁻¹' Iic u).indicator (fun v => w1 v * ψ u) := by
          ext v; simp [K, S, Set.indicator]
        rw [heq, setIntegral_indicator (hq_ext_cont.measurable measurableSet_Iic)]
        have hinter : Icc v_hat 1 ∩ (q_ext ⁻¹' Iic u) = Icc (vOfQ u) 1 := by
          ext v; simp only [mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
          constructor
          · intro ⟨hv, hqv⟩; rw [hq_ext_eq v hv] at hqv
            exact ⟨csInf_le (s := {w ∈ Icc v_hat 1 | q w ≤ u}) ⟨v_hat, fun w hw => hw.1.1⟩ ⟨hv, hqv⟩, hv.2⟩
          · intro ⟨hv1, hv2⟩
            have hv : v ∈ Icc v_hat 1 := ⟨hv_spec.1.1.trans hv1, hv2⟩
            refine ⟨hv, ?_⟩; rw [hq_ext_eq v hv, ← hv_spec.2]; exact hq_anti hv_spec.1 hv hv1
        rw [hinter, integral_mul_const, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hv_spec.1.2]
        have htu : ∫ v in (vOfQ u)..1, w1 v = t u := by dsimp only [t, T, F1, effDist, w1]; ring
        rw [htu]
      rw [hsub, mul_add, ← hlhs, hswap, hrhs, ← intervalIntegral.integral_const_mul]
      congr 1; · ring
      · congr 1; ext u; dsimp only [ψ, Market.cournotRev, Market.W]; ring
    -- D4: Split `B.sellerRev` at `v_hat` and assemble
    have hsplit_rev := intervalIntegral.integral_add_adjacent_intervals
      (hpay_x1_int_full.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2)))
      (hpay_x1_int_full.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hv_hat.1 hv_hat.2) right_mem_uIcc))
    have habove_pay : ∫ v in v_hat..1, (v * B.x1 v - B.s1 v) * w1 v =
        ∫ v in v_hat..1, (v * (F_riv v) ^ (M.n - 1) - srivOf M ρ hρ0 hρ1 F1 v) * w1 v := by
      rw [intervalIntegral.integral_of_le hv_hat.2, intervalIntegral.integral_of_le hv_hat.2,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [habove] with v hv
      rcases eq_or_lt_of_le (B.θ.hnonneg 0 v) with h0 | hpos
      · simp [w1, ← h0]
      · rw [(hv hpos).1, (hv hpos).2]
    have hrew_rev : B.sellerRev = (M.n : ℝ) * ∫ v in M.a..1, (v * B.x1 v - B.s1 v) * w1 v := by
      rw [hrev_x1]; congr 1; apply intervalIntegral.integral_congr; intro v _; dsimp only [w1]; ring
    rw [hrew_rev, ← hsplit_rev, mul_add, habove_pay, hfubini]
    unfold pathRev; dsimp only [ℓ]; ring
  exact ⟨q0, t0, ℓ, t, ht0_mem.1, ht0_mem.2, hmass_a, hℓ_nonneg, ht_mono, ht_bounds,
    hborder_q, hrent_bound, hrev_path⟩

end AnonymousBICMech

/-- **End-to-End Remark 1 (Arbitrary Anonymous BIC Deviations in Covered Markets)**:
In any covered market (`0 < M.a`) with nondecreasing Cournot marginal revenue `M.psi` on
`[M.a, 1]` and `0 ≤ M.psi M.a`, for EVERY arbitrary anonymous single-unit BIC mechanism
`B : AnonymousBICMech M` (allowing arbitrary visitor-count dependence, ex-post randomization,
and entry fees or subsidies) and EVERY Stage-2 sequentially rational continuation against rivals
at `SPA(ρ*)`, seller `0`'s expected revenue `B.sellerRev` is at most the symmetric equilibrium
revenue under `SPA(ρ*)^m` and `uniformVisit M`. -/
theorem end_to_end_remark1_bic (M : Market) (ha : 0 < M.a)
    (hpsi_mono : MonotoneOn M.psi (Icc M.a 1))
    (hpsi_a : 0 ≤ M.psi M.a)
    (B : AnonymousBICMech M)
    (hSR : B.IsSR_BIC M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le) :
    B.sellerRev ≤
      sellerRev M (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le) (uniformVisit M) 0 := by
  obtain ⟨P⟩ := M.exists_inverseDemand
  have hρa : M.rhoStar < M.a := M.rhoStar_lt_a ha
  obtain ⟨q0, t0, ℓ, t, ht0_nn, ht0_le1, hmass, hℓ_nn, ht_mono, ht_bds, hborder, hrent, hrev⟩ :=
    B.bic_quantity_path_reduction ha P M.rhoStar_nonneg hρa hSR
  rw [hrev, int_sellerRev_symmetric_rhoStar M ha P]
  exact remark1_arbitrary_bic_deviations M ha P hpsi_mono hpsi_a
    ht0_nn ht0_le1 hmass hℓ_nn ht_mono ht_bds hborder hrent

end AuctionCompetition

import CompetingLotteries.Perturb

/-!
# Continuations after a small change in the lottery

All sellers announce `SPA(H)`, except that seller `0` announces `(1 - δ) SPA(H) + δ λ`. This file
describes the continuations: rivals attract the same buyers (`pair_sym`), and the extra traffic
`u` of seller `0` falls where they offer more surplus than a rival, and rises where they offer less.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-! ### The distribution function of the reserve -/

section ResCDF

variable (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))

lemma measurableSet_res_le (v : ℝ) : MeasurableSet {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v} :=
  measurableSet_le measurable_subtype_coe measurable_const

lemma resCDF_nonneg (v : ℝ) : 0 ≤ resCDF κ v := measureReal_nonneg

lemma resCDF_le_one (v : ℝ) : resCDF κ v ≤ 1 := measureReal_le_one

lemma resCDF_mono : Monotone (resCDF κ) := fun _ _ h =>
  measureReal_mono (fun _ hr => le_trans hr h)

lemma resCDF_one : resCDF κ 1 = 1 := by
  have : {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ 1} = univ := by
    ext r; simpa using r.2.2
  unfold resCDF; rw [this]; exact probReal_univ

lemma resCDF_intervalIntegrable (x y : ℝ) : IntervalIntegrable (resCDF κ) volume x y :=
  (resCDF_mono κ).intervalIntegrable

end ResCDF

/-! ### Mixing two lotteries -/

/-- The lottery `(1 - δ) μ + δ λ`. -/
noncomputable def mixL (δ : Icc (0 : ℝ) 1) (μ lam : Lottery) : Lottery :=
  ⟨ENNReal.ofReal (1 - δ) • (μ : Measure HierarchicalMech) +
    ENNReal.ofReal δ • (lam : Measure HierarchicalMech), ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr δ.2.2) δ.2.1]
      simp⟩⟩

lemma lAlloc_mixL (M : Market) (δ : Icc (0 : ℝ) 1) (μ lam : Lottery) {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Iic 1)) (hnonneg : ∀ v ≤ 1, 0 ≤ F v) (hle1 : ∀ v ≤ 1, F v ≤ 1)
    {v : ℝ} (hv : v ≤ 1) :
    lAlloc M (mixL δ μ lam) F v = (1 - δ) * lAlloc M μ F v + δ * lAlloc M lam F v := by
  unfold lAlloc mixL
  change ∫ m, alloc M m F v ∂(ENNReal.ofReal (1 - δ) • (μ : Measure HierarchicalMech) +
    ENNReal.ofReal δ • (lam : Measure HierarchicalMech)) = _
  rw [integral_add_measure
    ((integrable_alloc M μ F hmono hnonneg hle1 hv).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_alloc M lam F hmono hnonneg hle1 hv).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr δ.2.2), ENNReal.toReal_ofReal δ.2.1]
  simp

lemma mixL_zero (μ lam : Lottery) : mixL ⟨0, le_rfl, zero_le_one⟩ μ lam = μ := by
  apply Subtype.ext
  change ENNReal.ofReal (1 - 0) • (μ : Measure HierarchicalMech) +
    ENNReal.ofReal 0 • (lam : Measure HierarchicalMech) = μ
  simp

/-! ### Rival symmetry for an arbitrary reserve distribution -/

lemma rrAlloc_intervalIntegrable (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))
    {F : ℝ → ℝ} (hF : ContinuousOn F (Iic 1)) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable (rrAlloc M (resCDF κ) F) volume x y :=
  (resCDF_intervalIntegrable κ x y).mul_continuousOn
    ((hF.pow _).mono fun _ ht => ht.2.trans (max_le hx hy))

lemma continuousOn_primitive {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : IntervalIntegrable φ volume a b) :
    ContinuousOn (fun x => ∫ t in a..x, φ t) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    (μ := volume) (f := φ) (a := a) (b := b) (by
      rw [uIcc_of_le hab]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hφ)
  rwa [uIcc_of_le hab] at h

/-- Two sellers who announce the same `SPA(H)` attract the same buyers at every value which has a
positive winning probability. -/
lemma pair_sym (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (θ : VisitStrategy M)
    (j k : Fin M.m)
    (hSR : ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
      (0 < θ.θ j v → rrSurplus M (resCDF κ) (effDist M θ k) v ≤
        rrSurplus M (resCDF κ) (effDist M θ j) v) ∧
      (0 < θ.θ k v → rrSurplus M (resCDF κ) (effDist M θ j) v ≤
        rrSurplus M (resCDF κ) (effDist M θ k) v))
    {v : ℝ} (hv : v ≤ 1) (hv0 : 0 ≤ v) (hHv : 0 < resCDF κ v) :
    effDist M θ j v = effDist M θ k v := by
  set H := resCDF κ
  set Fj := effDist M θ j
  set Fk := effDist M θ k
  set g : ℝ → ℝ := fun t => θ.θ j t * M.f t - θ.θ k t * M.f t
  set h : ℝ → ℝ := fun t => rrAlloc M H Fj t - rrAlloc M H Fk t
  have hFjc := effDist_continuousOn θ j
  have hFkc := effDist_continuousOn θ k
  have hg : IntervalIntegrable g volume 0 1 :=
    (θ.mul_f_intervalIntegrable j zero_le_one le_rfl).sub
      (θ.mul_f_intervalIntegrable k zero_le_one le_rfl)
  have hh : IntervalIntegrable h volume 0 1 :=
    (rrAlloc_intervalIntegrable M κ hFjc zero_le_one le_rfl).sub
      (rrAlloc_intervalIntegrable M κ hFkc zero_le_one le_rfl)
  have hDc : ContinuousOn (fun t => Fj t - Fk t) (Icc 0 1) :=
    (hFjc.sub hFkc).mono Icc_subset_Iic_self
  have hSeq : ∀ x ∈ Icc (0 : ℝ) 1, rrSurplus M H Fj x - rrSurplus M H Fk x = ∫ t in (0:ℝ)..x, h t := by
    intro x hx
    unfold rrSurplus
    rw [← intervalIntegral.integral_sub (rrAlloc_intervalIntegrable M κ hFjc zero_le_one hx.2)
      (rrAlloc_intervalIntegrable M κ hFkc zero_le_one hx.2)]
  have hSc : ContinuousOn (fun t => rrSurplus M H Fj t - rrSurplus M H Fk t) (Icc 0 1) :=
    (continuousOn_primitive zero_le_one hh).congr hSeq
  have hS0 : rrSurplus M H Fj 0 - rrSurplus M H Fk 0 = 0 := by simp [rrSurplus]
  have hibp := vs_indef_integral_mul_sub zero_le_one hg hh hDc hSc
    (fun x hx => by
      have h1 := effDist_sub θ j zero_le_one hx.2
      have h2 := effDist_sub θ k zero_le_one hx.2
      have h3 := intervalIntegral.integral_sub (θ.mul_f_intervalIntegrable j zero_le_one hx.2)
        (θ.mul_f_intervalIntegrable k zero_le_one hx.2)
      simp only [g]; rw [h3, ← h1, ← h2]; ring)
    (fun x hx => by rw [hS0, sub_zero]; exact hSeq x hx)
  have hD1 : Fj 1 - Fk 1 = 0 := by simp [Fj, Fk, vs_effDist_one]
  rw [hD1, hS0, zero_mul, mul_zero, sub_self] at hibp
  have hi1 : IntervalIntegrable
      (fun t => g t * (rrSurplus M H Fj t - rrSurplus M H Fk t)) volume 0 1 :=
    hg.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hSc)
  have hi2 : IntervalIntegrable (fun t => (Fj t - Fk t) * h t) volume 0 1 :=
    hh.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact hDc)
  rw [intervalIntegral.integral_add hi1 hi2] at hibp
  have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
  have hprod : ∀ t ≤ 1, 0 ≤ (Fj t - Fk t) * h t := by
    intro t ht
    have e : (Fj t - Fk t) * h t = H t * ((Fj t - Fk t) * (Fj t ^ (M.n - 1) - Fk t ^ (M.n - 1))) := by
      simp only [h, rrAlloc]; ring
    rw [e]
    refine mul_nonneg (resCDF_nonneg κ t) ?_
    rcases le_total (Fj t) (Fk t) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (pow_le_pow_left₀ (effDist_nonneg θ j ht) hle _))
    · exact mul_nonneg (sub_nonneg.mpr hle)
        (sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ k ht) hle _))
  have hterm1 : 0 ≤ ∫ t in (0 : ℝ)..1, g t * (rrSurplus M H Fj t - rrSurplus M H Fk t) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hSR] with t ht hmem
    by_cases hta : t < M.a
    · simp [g, M.hf_below t hta]
    · obtain ⟨h1, h2⟩ := ht ⟨not_lt.mp hta, hmem.2⟩
      have hf := M.f_nonneg_Iic hmem.2
      have e : g t * (rrSurplus M H Fj t - rrSurplus M H Fk t) =
        ((θ.θ j t - θ.θ k t) * (rrSurplus M H Fj t - rrSurplus M H Fk t)) * M.f t := by
        simp only [g]; ring
      rw [e]
      refine mul_nonneg ?_ hf
      rcases lt_trichotomy (rrSurplus M H Fj t) (rrSurplus M H Fk t) with hlt | heq | hgt
      · have : θ.θ j t = 0 := by
          by_contra hne
          exact absurd (h1 (lt_of_le_of_ne (θ.hnonneg j t) (Ne.symm hne))) (not_le.mpr hlt)
        rw [this]; nlinarith [θ.hnonneg k t]
      · rw [heq, sub_self, mul_zero]
      · have : θ.θ k t = 0 := by
          by_contra hne
          exact absurd (h2 (lt_of_le_of_ne (θ.hnonneg k t) (Ne.symm hne))) (not_le.mpr hgt)
        rw [this]; nlinarith [θ.hnonneg j t]
  have hzero : ∫ t in (0 : ℝ)..1, (Fj t - Fk t) * h t = 0 := by
    have : 0 ≤ ∫ t in (0 : ℝ)..1, (Fj t - Fk t) * h t :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht => hprod t ht.2
    linarith
  rcases hv.eq_or_lt with rfl | hv1
  · simp [Fj, Fk, vs_effDist_one]
  by_contra hne
  -- the integrand is positive near `v` on the right
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun t ht => hprod t ht.2) hi2).mp hzero
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
  have hcv : ContinuousWithinAt (fun t => Fj t - Fk t) (Icc v 1) v :=
    (hDc v ⟨hv0, hv⟩).mono (Icc_subset_Icc hv0 le_rfl)
  have hev : ∀ᶠ t in 𝓝[Icc v 1] v, Fj t - Fk t ≠ 0 :=
    hcv.eventually_ne (sub_ne_zero.mpr hne)
  have hev' : ∀ᶠ t in 𝓝[>] v, Fj t - Fk t ≠ 0 ∧ t < 1 := by
    have h1 : 𝓝[>] v = 𝓝[Ioo v 1] v := (nhdsWithin_Ioo_eq_nhdsGT hv1).symm
    rw [h1]
    exact (hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and
      (eventually_nhdsWithin_of_forall fun t ht => ht.2)
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev'
  have hpos : (0 : ENNReal) < volume (Ioo v w) := by simpa using hw
  have hnull : volume (Ioo v w) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.mp hae)
    obtain ⟨hne', ht1⟩ := hsub ht
    simp only [mem_ofPred_eq, Classical.not_imp]
    refine ⟨⟨hv0.trans_lt ht.1, ht1.le⟩, ?_⟩
    have hHt : H t ≠ 0 := (hHv.trans_le (resCDF_mono κ ht.1.le)).ne'
    have hpow : Fj t ^ (M.n - 1) - Fk t ^ (M.n - 1) ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      exact hne' (sub_eq_zero.mpr
        ((pow_left_inj₀ (effDist_nonneg θ j ht1.le) (effDist_nonneg θ k ht1.le) hn1).mp heq))
    have e : (Fj t - Fk t) * h t = H t * ((Fj t - Fk t) * (Fj t ^ (M.n - 1) - Fk t ^ (M.n - 1))) := by
      simp only [h, rrAlloc]; ring
    rw [e]
    simp only [Pi.zero_apply]
    exact mul_ne_zero hHt (mul_ne_zero hne' hpow)
  exact absurd hnull hpos.ne'

/-! ### The data of a continuation -/

/-- A continuation after seller `0` replaces `SPA(H)` by `(1 - δ) SPA(H) + δ λ`. -/
structure Pert (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (lam : Lottery)
    (δ : Icc (0 : ℝ) 1) where
  θ : VisitStrategy M
  sr : IsSRL M (Function.update (fun _ => randSPA κ) (0 : Fin M.m) (mixL δ (randSPA κ) lam)) θ

namespace Pert

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ)

/-- Distribution of bids at seller `0`. -/
noncomputable def F1 : ℝ → ℝ := effDist M P.θ 0

/-- Common distribution of bids at the rivals. -/
noncomputable def Fr : ℝ → ℝ := FrivOf M P.F1

/-- Extra traffic of seller `0` above `v`. -/
noncomputable def u (v : ℝ) : ℝ := M.A v - P.F1 v

/-- Winning probability under `λ`. -/
noncomputable def X (v : ℝ) : ℝ := lAlloc M lam P.F1 v

/-- Advantage of seller `0` over a rival in winning probability. -/
noncomputable def φ (v : ℝ) : ℝ :=
  (1 - δ) * rrAlloc M (resCDF κ) P.F1 v + δ * P.X v - rrAlloc M (resCDF κ) P.Fr v

/-- Advantage of seller `0` over a rival in surplus. -/
noncomputable def S (v : ℝ) : ℝ := ∫ t in (0 : ℝ)..v, P.φ t

lemma F1_mono : MonotoneOn P.F1 (Iic 1) := vs_effDist_monotoneOn P.θ 0
lemma F1_cont : ContinuousOn P.F1 (Iic 1) := effDist_continuousOn P.θ 0
lemma F1_mem {v : ℝ} (hv : v ≤ 1) : P.F1 v ∈ Icc (0 : ℝ) 1 :=
  ⟨effDist_nonneg P.θ 0 hv, effDist_le_one P.θ 0 hv⟩

lemma Fr_eq (v : ℝ) : P.Fr v = M.A v + P.u v / ((M.m : ℝ) - 1) := by
  have h1 := M.m_sub_one_pos_real.ne'
  have h2 := M.m_pos_real.ne'
  unfold Fr FrivOf u Market.A
  field_simp
  ring

lemma Fr_cont : ContinuousOn P.Fr (Iic 1) :=
  continuousOn_const.sub ((P.F1_cont.sub M.F_continuousOn_Iic).div_const _)

lemma Fr_mem {v : ℝ} (hv : v ≤ 1) : P.Fr v ∈ Icc (0 : ℝ) 1 := by
  have h := vs_effDist_mem_Icc P.θ 0 hv
  have hF := M.F_mem_Icc_Iic hv
  have hm : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hm1 := M.m_sub_one_pos_real
  unfold Fr FrivOf F1
  constructor
  · rw [sub_nonneg, div_le_one hm1]; linarith [h.2, hF.1]
  · have : 0 ≤ (effDist M P.θ 0 v - M.F v) / ((M.m : ℝ) - 1) := div_nonneg (by linarith [h.1]) hm1.le
    linarith

lemma u_cont : ContinuousOn P.u (Iic 1) := M.A_continuousOn_Iic.sub P.F1_cont

lemma u_one : P.u 1 = 0 := by
  unfold u F1; rw [M.A_one, vs_effDist_one, sub_self]

lemma u_below {v : ℝ} (hv : v ≤ M.a) : P.u v = P.u M.a := by
  unfold u F1 Market.A
  rw [effDist_const_below_a P.θ 0 hv, M.hF_below v hv, M.hF_a]

lemma X_intervalIntegrable {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable P.X volume x y :=
  lAlloc_intervalIntegrable M lam P.F1 P.F1_mono (fun _ h => (P.F1_mem h).1)
    (fun _ h => (P.F1_mem h).2) hx hy

lemma X_nonneg {v : ℝ} (hv : v ≤ 1) : 0 ≤ P.X v := lAlloc_nonneg M lam P.F1 (fun _ h => (P.F1_mem h).1) hv

lemma X_le_one {v : ℝ} (hv : v ≤ 1) : P.X v ≤ 1 :=
  lAlloc_le_one M lam P.F1 P.F1_mono (fun _ h => (P.F1_mem h).1) (fun _ h => (P.F1_mem h).2) hv

lemma φ_intervalIntegrable {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable P.φ volume x y :=
  (((rrAlloc_intervalIntegrable M κ P.F1_cont hx hy).const_mul _).add
    ((P.X_intervalIntegrable hx hy).const_mul _)).sub (rrAlloc_intervalIntegrable M κ P.Fr_cont hx hy)

lemma S_sub {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) : P.S y - P.S x = ∫ t in x..y, P.φ t := by
  unfold S
  have := intervalIntegral.integral_add_adjacent_intervals (P.φ_intervalIntegrable zero_le_one hx)
    (P.φ_intervalIntegrable hx hy)
  linarith

lemma S_cont : ContinuousOn P.S (Icc 0 1) :=
  continuousOn_primitive zero_le_one (P.φ_intervalIntegrable zero_le_one le_rfl)

/-- The surplus of seller `0`. -/
lemma surplus_zero {v : ℝ} (_hv0 : 0 ≤ v) (hv : v ≤ 1) :
    lSurplus M (mixL δ (randSPA κ) lam) P.F1 v = rrSurplus M (resCDF κ) P.Fr v + P.S v := by
  unfold lSurplus rrSurplus S
  rw [← intervalIntegral.integral_add (rrAlloc_intervalIntegrable M κ P.Fr_cont zero_le_one hv)
    (P.φ_intervalIntegrable zero_le_one hv)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht1 : t ≤ 1 := ht.2.trans (max_le zero_le_one hv)
  rw [lAlloc_mixL M δ _ _ P.F1_mono (fun _ h => (P.F1_mem h).1) (fun _ h => (P.F1_mem h).2) ht1,
    lAlloc_randSPA M κ P.F1_mono ht1]
  unfold φ X; ring

lemma alloc_zero {v : ℝ} (hv : v ≤ 1) :
    lAlloc M (mixL δ (randSPA κ) lam) P.F1 v = rrAlloc M (resCDF κ) P.Fr v + P.φ v := by
  rw [lAlloc_mixL M δ _ _ P.F1_mono (fun _ h => (P.F1_mem h).1) (fun _ h => (P.F1_mem h).2) hv,
    lAlloc_randSPA M κ P.F1_mono hv]
  unfold φ X; ring

/-- Rivals share the distribution `Fr` wherever they sell. -/
lemma rival_eq {k : Fin M.m} (hk : k ≠ 0) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1)
    (hH : 0 < resCDF κ v) : effDist M P.θ k v = P.Fr v := by
  have hpair : ∀ j : Fin M.m, j ≠ 0 → effDist M P.θ j v = effDist M P.θ k v := by
    intro j hj
    refine pair_sym M κ P.θ j k ?_ hv hv0 hH
    have hsr := P.sr
    unfold IsSRL at hsr
    rw [ae_restrict_iff' measurableSet_Icc] at hsr ⊢
    filter_upwards [hsr] with t ht hmem
    have hs : ∀ i : Fin M.m, i ≠ 0 →
        lSurplus M (Function.update (fun _ => randSPA κ) (0 : Fin M.m) (mixL δ (randSPA κ) lam) i)
          (effDist M P.θ i) t = rrSurplus M (resCDF κ) (effDist M P.θ i) t := fun i hi => by
      rw [Function.update_of_ne hi]
      exact lSurplus_randSPA M κ (vs_effDist_monotoneOn P.θ i) hmem.2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ht hmem j k h; rwa [hs j hj, hs k hk] at this
    · have := ht hmem k j h; rwa [hs j hj, hs k hk] at this
  have hsum := effDist_sum_one_sub P.θ hv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m))] at hsum
  have hr : ∑ j ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M P.θ j v) =
      ((M.m : ℝ) - 1) * (1 - effDist M P.θ k v) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [hpair j (Finset.ne_of_mem_erase hj)]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by have := M.hm; omega : 1 ≤ M.m), Nat.cast_one]
  rw [hr] at hsum
  have hm1 := M.m_sub_one_pos_real.ne'
  unfold Fr FrivOf F1
  field_simp
  linarith

/-- Buyers visit only seller `0` where that seller offers strictly more surplus than a rival, and
only rivals where they offer strictly less. -/
lemma visit_sign : ∀ᵐ v, v ∈ Icc M.a 1 →
    (0 < P.S v → P.θ.θ 0 v = 1) ∧ (P.S v < 0 → P.θ.θ 0 v = 0) := by
  have hsr := P.sr
  unfold IsSRL at hsr
  rw [ae_restrict_iff' measurableSet_Icc] at hsr
  filter_upwards [hsr] with v hv hmem
  have hv0 : 0 ≤ v := M.ha0.trans hmem.1
  have h0 : lSurplus M (Function.update (fun _ => randSPA κ) (0 : Fin M.m)
      (mixL δ (randSPA κ) lam) 0) (effDist M P.θ 0) v = rrSurplus M (resCDF κ) P.Fr v + P.S v := by
    rw [Function.update_self]; exact P.surplus_zero hv0 hmem.2
  have hk : ∀ k : Fin M.m, k ≠ 0 → lSurplus M (Function.update (fun _ => randSPA κ) (0 : Fin M.m)
      (mixL δ (randSPA κ) lam) k) (effDist M P.θ k) v = rrSurplus M (resCDF κ) P.Fr v := by
    intro k hk
    rw [Function.update_of_ne hk, lSurplus_randSPA M κ (vs_effDist_monotoneOn P.θ k) hmem.2]
    unfold rrSurplus
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hv0] at ht
    simp only [rrAlloc]
    rcases (resCDF_nonneg κ t).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [P.rival_eq hk ht.1 (ht.2.trans hmem.2) h]
  constructor
  · intro hS
    have hz : ∀ k ∈ Finset.univ.erase (0 : Fin M.m), P.θ.θ k v = 0 := by
      intro k hk'
      have hk0 := Finset.ne_of_mem_erase hk'
      by_contra hne
      have := hv hmem k 0 (lt_of_le_of_ne (P.θ.hnonneg k v) (Ne.symm hne))
      rw [h0, hk k hk0] at this; linarith
    have hsum := P.θ.hsum v hmem
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m)), Finset.sum_eq_zero hz,
      add_zero] at hsum
  · intro hS
    by_contra hne
    have := hv hmem 0 (rivalIdx M) (lt_of_le_of_ne (P.θ.hnonneg 0 v) (Ne.symm hne))
    rw [h0, hk _ (rivalIdx_ne_zero M)] at this; linarith

/-! ### Slopes of the extra traffic -/

lemma u_sub {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    P.u y - P.u x = ∫ t in x..y, (1 / (M.m : ℝ) - P.θ.θ 0 t) * M.f t := by
  have h1 := effDist_sub P.θ 0 hx hy
  have h2 := M.integral_f hx hy
  have h3 : ∫ t in x..y, (1 / (M.m : ℝ) - P.θ.θ 0 t) * M.f t =
      1 / (M.m : ℝ) * (∫ t in x..y, M.f t) - ∫ t in x..y, P.θ.θ 0 t * M.f t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((M.f_intervalIntegrable hx hy).const_mul _) (P.θ.mul_f_intervalIntegrable 0 hx hy)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [h3, ← h1, h2]
  unfold u F1 Market.A
  have := M.m_pos_real.ne'
  field_simp; ring

lemma slope_integrable {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable (fun t => (1 / (M.m : ℝ) - P.θ.θ 0 t) * M.f t) volume x y :=
  (((M.f_intervalIntegrable hx hy).const_mul (1 / (M.m : ℝ))).sub
    (P.θ.mul_f_intervalIntegrable 0 hx hy)).congr fun t _ => by ring

lemma inv_m_le_half : 1 / (M.m : ℝ) ≤ 1 / 2 := by
  have hm : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  exact one_div_le_one_div_of_le two_pos hm

/-- Slope bounds with a constant lower bound `c` for `f / m` on the interval. -/
lemma slope_pos {x y c : ℝ} (hxy : x ≤ y) (hy : y ≤ 1)
    (hc : ∀ t ∈ Ioo x y, c ≤ M.f t / M.m) (hS : ∀ z ∈ Ioo x y, 0 < P.S z)
    (hfa : ∀ t ∈ Ioo x y, t < M.a → c ≤ 0) : P.u y ≤ P.u x - c * (y - x) := by
  have h := P.u_sub (hxy.trans hy) hy
  have hle : ∫ t in x..y, (1 / (M.m : ℝ) - P.θ.θ 0 t) * M.f t ≤ ∫ _t in x..y, -c := by
    refine integral_mono_Ioo_ae hxy (P.slope_integrable (hxy.trans hy) hy)
      intervalIntegrable_const ?_
    filter_upwards [P.visit_sign] with t ht hmem
    by_cases hta : t < M.a
    · rw [M.hf_below t hta, mul_zero]; linarith [hfa t hmem hta]
    · rw [(ht ⟨not_lt.mp hta, hmem.2.le.trans hy⟩).1 (hS t hmem)]
      have h1 := hc t hmem
      have h2 := M.f_nonneg_Iic (hmem.2.le.trans hy)
      have h3 := inv_m_le_half (M := M)
      have h4 : M.f t / M.m = 1 / (M.m : ℝ) * M.f t := by ring
      nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma slope_neg {x y c : ℝ} (hxy : x ≤ y) (hy : y ≤ 1)
    (hc : ∀ t ∈ Ioo x y, c ≤ M.f t / M.m) (hS : ∀ z ∈ Ioo x y, P.S z < 0)
    (hfa : ∀ t ∈ Ioo x y, t < M.a → c ≤ 0) : P.u x + c * (y - x) ≤ P.u y := by
  have h := P.u_sub (hxy.trans hy) hy
  have hle : ∫ _t in x..y, c ≤ ∫ t in x..y, (1 / (M.m : ℝ) - P.θ.θ 0 t) * M.f t := by
    refine integral_mono_Ioo_ae hxy intervalIntegrable_const
      (P.slope_integrable (hxy.trans hy) hy) ?_
    filter_upwards [P.visit_sign] with t ht hmem
    by_cases hta : t < M.a
    · rw [M.hf_below t hta, mul_zero]; exact hfa t hmem hta
    · rw [(ht ⟨not_lt.mp hta, hmem.2.le.trans hy⟩).2 (hS t hmem)]
      have h1 := hc t hmem
      have h4 : M.f t / M.m = 1 / (M.m : ℝ) * M.f t := by ring
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma slope_pos_weak {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) (hS : ∀ z ∈ Ioo x y, 0 < P.S z) :
    P.u y ≤ P.u x := by
  have := P.slope_pos (c := 0) hxy hy
    (fun t ht => div_nonneg (M.f_nonneg_Iic (ht.2.le.trans hy)) M.m_pos_real.le) hS
    (fun _ _ _ => le_rfl)
  linarith

lemma slope_neg_weak {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) (hS : ∀ z ∈ Ioo x y, P.S z < 0) :
    P.u x ≤ P.u y := by
  have := P.slope_neg (c := 0) hxy hy
    (fun t ht => div_nonneg (M.f_nonneg_Iic (ht.2.le.trans hy)) M.m_pos_real.le) hS
    (fun _ _ _ => le_rfl)
  linarith

end Pert

/-- A positive lower bound for `f / m` on `[a, 1]`. -/
lemma exists_slope (M : Market) : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc M.a 1, c ≤ M.f t / M.m := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr M.ha1.le) M.hf_cont
  exact ⟨M.f t₀ / M.m, div_pos (M.hf_pos t₀ ht₀) M.m_pos_real,
    fun t ht => div_le_div_of_nonneg_right (hmin ht) M.m_pos_real.le⟩

end CompetingLotteries

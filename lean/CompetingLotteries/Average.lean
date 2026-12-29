import CompetingLotteries.SpaCond

/-!
# The conditions hold with equality

If the reserve has no atoms in `(a, 1)`, the average over `r₀ ∼ H` of the first-order condition for
`SPA(r₀)` is zero. As each condition is an inequality, they all hold with equality.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}

/-- No atoms above `a`, nor at `a` if nobody uses a lower reserve (and `a > 0`). -/
def NoAtoms (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Prop :=
  (∀ y : Icc (0 : ℝ) 1, M.a < y → (y : ℝ) < 1 → (κ : Measure (Icc (0 : ℝ) 1)) {y} = 0) ∧
  (Low M κ ∨ M.a = 0 ∨ ∀ y : Icc (0 : ℝ) 1, (y : ℝ) = M.a → (κ : Measure (Icc (0 : ℝ) 1)) {y} = 0)

/-- First-order condition for `SPA(r)`. -/
noncomputable def LL (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (r : ℝ) : ℝ :=
  if r < M.a then WW M κ M.a - C0 M κ + (M.a - r) * BB M κ else WW M κ r - C0 M κ

lemma resCDF_eq_lt {y : Icc (0 : ℝ) 1} (hy : (κ : Measure (Icc (0 : ℝ) 1)) {y} = 0) :
    (κ : Measure (Icc (0 : ℝ) 1)).real {r : Icc (0 : ℝ) 1 | (r : ℝ) < y} = resCDF κ y := by
  unfold resCDF
  refine measureReal_congr ?_
  have h : ∀ᵐ r ∂(κ : Measure (Icc (0 : ℝ) 1)), r ≠ y := by
    rw [ae_iff]; simpa using hy
  filter_upwards [h] with r hr
  exact ⟨fun h' => le_of_lt h', fun h' => lt_of_le_of_ne h' fun e => hr (Subtype.ext e)⟩

/-- `E[1{a < r < 1} r A(r)^n]`. -/
noncomputable def GA (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : ℝ :=
  ∫ r : Icc (0 : ℝ) 1, (if M.a < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r else 0)
    ∂(κ : Measure (Icc (0 : ℝ) 1))

lemma GA_integrable : Integrable (fun r : Icc (0 : ℝ) 1 =>
    if M.a < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r else 0) (κ : Measure (Icc (0 : ℝ) 1)) := by
  refine Integrable.of_bound (Measurable.ite
    ((measurableSet_lt_res M.a).inter (measurableSet_res_lt 1)) GG_sub_measurable
    measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun r => ?_)
  have hG := GG_mem (M := M) r.2
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg hG.1]; exact hG.2
  · rw [norm_zero]; exact zero_le_one

lemma EA_integrable : Integrable (fun r : Icc (0 : ℝ) 1 => if (r : ℝ) ≤ M.a then (r : ℝ) else 0)
    (κ : Measure (Icc (0 : ℝ) 1)) := by
  refine Integrable.of_bound (Measurable.ite (measurableSet_res_le M.a) measurable_subtype_coe
    measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun r => ?_)
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg r.2.1]; exact r.2.2
  · rw [norm_zero]; exact zero_le_one

/-- Fubini for `TT`. -/
lemma avg_TT (hna : ∀ y : Icc (0 : ℝ) 1, M.a < y → (y : ℝ) < 1 →
    (κ : Measure (Icc (0 : ℝ) 1)) {y} = 0) :
    Integrable (fun r₀ : Icc (0 : ℝ) 1 => TT M κ (max r₀ M.a)) (κ : Measure (Icc (0 : ℝ) 1)) ∧
    ∫ r₀ : Icc (0 : ℝ) 1, TT M κ (max r₀ M.a) ∂(κ : Measure (Icc (0 : ℝ) 1)) = GA M κ := by
  set μ := (κ : Measure (Icc (0 : ℝ) 1))
  let S : Icc (0 : ℝ) 1 → ℝ := fun r =>
    if M.a < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0
  have hSm : Measurable S := TT_integrand_measurable M.a
  have hS0 : ∀ r, 0 ≤ S r := fun r => by
    simp only [S]; split_ifs
    · exact div_nonneg (GG_mem r.2).1 (resCDF_nonneg κ _)
    · exact le_rfl
  let f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ := fun p => if (p.1 : ℝ) < p.2 then S p.2 else 0
  have hset : MeasurableSet {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 | (p.1 : ℝ) < p.2} :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
      (measurable_subtype_coe.comp measurable_snd)
  have hfm : Measurable f := Measurable.ite hset (hSm.comp measurable_snd) measurable_const
  have hTT : ∀ r₀ : Icc (0 : ℝ) 1, TT M κ (max r₀ M.a) = ∫ r, f (r₀, r) ∂μ := fun r₀ => by
    unfold TT
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [f, S, max_lt_iff]
    by_cases h1 : (r₀ : ℝ) < r <;> by_cases h2 : M.a < (r : ℝ) <;>
      by_cases h3 : (r : ℝ) < 1 <;> simp [h1, h2, h3]
  have hin : ∀ r : Icc (0 : ℝ) 1, ∫ r₀, f (r₀, r) ∂μ =
      S r * μ.real {r₀ : Icc (0 : ℝ) 1 | (r₀ : ℝ) < r} := fun r => by
    have : ∀ r₀ : Icc (0 : ℝ) 1, f (r₀, r) =
        ({r₀ : Icc (0 : ℝ) 1 | (r₀ : ℝ) < r}).indicator (fun _ => S r) r₀ := fun r₀ => by
      simp only [f, indicator, mem_ofPred_eq]
    simp_rw [this]
    rw [integral_indicator_const _ (measurableSet_res_lt _), smul_eq_mul, mul_comm]
  have hval : ∀ᵐ r ∂μ, S r * μ.real {r₀ : Icc (0 : ℝ) 1 | (r₀ : ℝ) < r} =
      if M.a < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r else 0 := by
    filter_upwards [ae_resCDF_pos κ] with r hr
    simp only [S]
    split_ifs with h
    · rw [resCDF_eq_lt (hna r h.1 h.2), div_mul_cancel₀ _ hr.ne']
    · rw [zero_mul]
  have hfi : Integrable f (μ.prod μ) := by
    rw [integrable_prod_iff' hfm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun r => ?_
      refine Integrable.of_bound (hfm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (S r) (Eventually.of_forall fun r₀ => ?_)
      simp only [f]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (hS0 r)]
      · rw [norm_zero]; exact hS0 r
    · refine (GA_integrable (M := M) (κ := κ)).congr ?_
      filter_upwards [hval] with r hr
      rw [← hr, ← hin r]
      refine integral_congr_ae (Eventually.of_forall fun r₀ => ?_)
      simp only [f]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (hS0 r)]
      · rw [norm_zero]
  simp_rw [hTT]
  refine ⟨hfi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun r₀ r => f (r₀, r)) hfi]
  unfold GA
  refine integral_congr_ae ?_
  filter_upwards [hval] with r hr
  rw [hin r, hr]

lemma avg_pos_part : Integrable (fun r : Icc (0 : ℝ) 1 => max (M.a - r) 0)
      (κ : Measure (Icc (0 : ℝ) 1)) ∧
    ∫ r : Icc (0 : ℝ) 1, max (M.a - r) 0 ∂(κ : Measure (Icc (0 : ℝ) 1)) = I0 M κ := by
  have ha0 := M.ha0
  have ha1 := M.ha1.le
  let ψ : ℝ → ℝ := fun v => if v ≤ M.a then 1 else 0
  have hanti : Antitone ψ := fun x y hxy => by
    simp only [ψ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | (exfalso; linarith)
  have hψ : ∀ x y : ℝ, IntervalIntegrable ψ volume x y := fun x y => hanti.intervalIntegrable
  have e : ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 → ∫ v in r..1, ψ v = max (M.a - r) 0 := by
    intro r hr
    have hz : ∀ x y, M.a ≤ x → x ≤ y → ∫ v in x..y, ψ v = 0 := fun x y hx hxy => by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hxy] at ht
      simp only [ψ, ite_eq_right (not_le.mpr (hx.trans_lt ht.1))]
    rcases le_total r M.a with h | h
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hψ r M.a) (hψ M.a 1),
        hz M.a 1 le_rfl ha1, max_eq_left (by linarith), add_zero]
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun t ht => ?_)]
      · simp
      · rw [uIcc_of_le h] at ht; simp only [ψ, ite_eq_left ht.2]
    · rw [hz r 1 h hr.2, max_eq_right (by linarith)]
  constructor
  · exact (continuous_const.sub continuous_subtype_val |>.max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have h := avg_tail κ (hψ 0 1)
    rw [integral_congr_ae (Eventually.of_forall fun r : Icc (0 : ℝ) 1 => (e r r.2).symm), h]
    have hi : ∀ x y : ℝ, IntervalIntegrable (fun v => resCDF κ v * ψ v) volume x y := fun x y =>
      have hb : ∀ v, ‖ψ v‖ ≤ 1 := fun v => by simp only [ψ]; split_ifs <;> simp
      ⟨Integrable.mul_bdd (c := 1) (resCDF_intervalIntegrable κ x y).1
          hanti.measurable.aestronglyMeasurable (Eventually.of_forall hb),
        Integrable.mul_bdd (c := 1) (resCDF_intervalIntegrable κ x y).2
          hanti.measurable.aestronglyMeasurable (Eventually.of_forall hb)⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 M.a) (hi M.a 1)]
    have e1 : ∫ v in M.a..1, resCDF κ v * ψ v = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le ha1] at ht
      simp only [ψ, ite_eq_right (not_le.mpr ht.1), mul_zero]
    rw [e1, add_zero]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha0] at ht
    simp only [ψ, ite_eq_left ht.2, mul_one]

lemma GE_split : GE M κ = GA M κ + M.A M.a ^ M.n * EA M κ := by
  unfold GE GA EA
  rw [← integral_const_mul, ← integral_add GA_integrable (EA_integrable.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only
  by_cases h : (r : ℝ) ≤ M.a
  · have h1 : (r : ℝ) < 1 := h.trans_lt M.ha1
    have hAt : M.A r = M.A M.a := by unfold Market.A; rw [M.hF_below r h, M.hF_a]
    simp only [h1, h, not_lt.mpr h, false_and, ite_true, ite_false, GG, hAt]; ring
  · by_cases h1 : (r : ℝ) < 1 <;> simp [h, h1, not_le.mp h]

/-- The average of the first-order conditions is zero. -/
lemma avg_LL (hna : NoAtoms M κ) :
    Integrable (fun r : Icc (0 : ℝ) 1 => LL M κ r) (κ : Measure (Icc (0 : ℝ) 1)) ∧
    ∫ r : Icc (0 : ℝ) 1, LL M κ r ∂(κ : Measure (Icc (0 : ℝ) 1)) = 0 := by
  obtain ⟨hTi, hT⟩ := avg_TT hna.1
  obtain ⟨hpi, hp⟩ := avg_pos_part (M := M) (κ := κ)
  set μ := (κ : Measure (Icc (0 : ℝ) 1))
  have hPi : Integrable (fun r : Icc (0 : ℝ) 1 => PP M r) μ :=
    integrable_of_continuousOn κ (continuousOn_const.mul
      (continuousOn_tail (Aψ_intervalIntegrable zero_le_one le_rfl)))
  have hP : ∫ r : Icc (0 : ℝ) 1, PP M r ∂μ =
      (1 / M.m) * ∫ v in (0 : ℝ)..1, resCDF κ v * (M.A v ^ (M.n - 1) * virt M v) := by
    unfold PP
    rw [integral_const_mul, avg_tail κ (Aψ_intervalIntegrable zero_le_one le_rfl)]
  set q : ℝ := M.A M.a ^ (M.n - 1) * (kc M * M.A M.a * EA M κ / I0 M κ) with hq
  -- the extra term
  have hqI : q * I0 M κ = kc M * (M.A M.a ^ M.n * EA M κ) := by
    by_cases hL : Low M κ
    · have hI : 0 < I0 M κ := hL.I_pos
      rw [hq, A_pow_n]; field_simp
    · have hI : I0 M κ = 0 := by
        unfold I0
        rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
        have hae : ∀ᵐ y : ℝ, y ≠ M.a := by simp [ae_iff, measure_singleton]
        filter_upwards [hae] with t ht hmem
        rw [uIoc_of_le M.ha0] at hmem
        exact resCDF_zero_of_not_low hL (lt_of_le_of_ne hmem.2 ht)
      have hE : EA M κ = 0 := by
        unfold EA
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
        have hna' := hna.2.resolve_left hL
        have hge : ∀ᵐ r : Icc (0 : ℝ) 1 ∂μ, M.a ≤ (r : ℝ) := by
          filter_upwards [ae_resCDF_pos κ] with r hr
          by_contra h
          rw [resCDF_zero_of_not_low hL (not_le.mp h)] at hr
          exact lt_irrefl _ hr
        rcases hna' with h0 | h0
        · filter_upwards [hge] with r hr
          split_ifs with h
          · rw [le_antisymm h hr, h0]
          · rfl
        · have hne : ∀ᵐ r : Icc (0 : ℝ) 1 ∂μ, r ≠ ⟨M.a, M.ha0, M.ha1.le⟩ := by
            rw [ae_iff]; simpa using h0 ⟨M.a, M.ha0, M.ha1.le⟩ rfl
          filter_upwards [hge, hne] with r hr hr'
          rw [ite_eq_right]
          exact fun h => hr' (Subtype.ext (le_antisymm h hr))
      rw [hI, hE]; ring
  have hLL : ∀ᵐ r : Icc (0 : ℝ) 1 ∂μ, PP M r + q * max (M.a - r) 0 + kc M * TT M κ (max r M.a) -
      C0 M κ = LL M κ r := by
    refine Eventually.of_forall fun r => ?_
    unfold LL
    split_ifs with h
    · rw [PP_below h.le, max_eq_left (by linarith), max_eq_right h.le, hq]
      unfold WW BB
      ring
    · push Not at h
      rw [max_eq_right (by linarith), max_eq_left h]
      unfold WW; ring
  have hi := ((hPi.add (hpi.const_mul q)).add (hTi.const_mul (kc M))).sub (integrable_const (C0 M κ))
  refine ⟨hi.congr hLL, ?_⟩
  rw [← integral_congr_ae hLL]
  have e1 := integral_sub ((hPi.add (hpi.const_mul q)).add (hTi.const_mul (kc M)))
    (integrable_const (C0 M κ))
  have e2 := integral_add (hPi.add (hpi.const_mul q)) (hTi.const_mul (kc M))
  have e3 := integral_add hPi (hpi.const_mul q)
  simp only [Pi.add_apply] at e1 e2 e3
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, hP, hp, hT, hqI]
  have hc : ∫ _r : Icc (0 : ℝ) 1, C0 M κ ∂μ = C0 M κ := by simp [μ]
  rw [hc]
  unfold C0
  rw [GE_split]; ring

/-- Every condition holds with equality almost surely. -/
theorem LL_eq_zero (heq : IsEquilibrium M (fun _ => randSPA κ)) (hna : NoAtoms M κ) :
    ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), LL M κ r = 0 := by
  obtain ⟨hi, h0⟩ := avg_LL hna
  have hle : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), 0 ≤ -LL M κ r := by
    filter_upwards [ae_resCDF_pos κ] with r hr
    unfold LL
    split_ifs with h
    · have hL : Low M κ := ⟨r, r.2.1, h, hr⟩
      linarith [spa_low heq hL r.2.1 h.le]
    · linarith [spa_high heq (not_lt.mp h) r.2.2 hr]
  have h1 := (integral_eq_zero_iff_of_nonneg_ae hle hi.neg).mp (by
    rw [integral_neg, h0, neg_zero])
  filter_upwards [h1] with r hr
  simp only [Pi.zero_apply, neg_eq_zero] at hr
  exact hr

/-- In the low case, the condition at `a` holds with equality, and so does the slope condition
below `a`, which pins down the mean reserve. -/
theorem low_equalities (heq : IsEquilibrium M (fun _ => randSPA κ)) (hna : NoAtoms M κ)
    (hL : Low M κ) : WW M κ M.a = C0 M κ ∧ BB M κ = 0 := by
  have h0 := spa_low heq hL le_rfl M.ha0
  have ha := spa_low heq hL M.ha0 le_rfl
  have hae := LL_eq_zero heq hna
  obtain ⟨v₀, hv0, hva, hH⟩ := id hL
  have hapos : 0 < M.a := hv0.trans_lt hva
  rw [sub_self, zero_mul, add_zero] at ha
  rw [sub_zero] at h0
  -- a reserve below `a` at which the condition holds with equality
  obtain ⟨r, hrv, hr⟩ : ∃ r : Icc (0 : ℝ) 1, (r : ℝ) ≤ v₀ ∧ LL M κ r = 0 := by
    by_contra hcon
    push Not at hcon
    have : (κ : Measure (Icc (0 : ℝ) 1)) {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v₀} = 0 :=
      measure_mono_null (fun r hr => hcon r hr) (ae_iff.mp hae)
    unfold resCDF at hH
    rw [measureReal_def, this] at hH
    simp at hH
  have hra : (r : ℝ) < M.a := hrv.trans_lt hva
  rw [LL, ite_eq_left hra] at hr
  rcases r.2.1.eq_or_lt with hr0 | hr0
  · -- the only such reserve may be zero
    rw [← hr0, sub_zero] at hr
    by_cases hB : BB M κ = 0
    · exact ⟨by rw [hB, mul_zero] at hr; linarith, hB⟩
    exfalso
    have hBpos : 0 < BB M κ := by
      refine lt_of_le_of_ne ?_ (Ne.symm hB)
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hapos hneg
      linarith
    have hE : EA M κ = 0 := by
      unfold EA
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
      filter_upwards [hae] with s hs
      split_ifs with hsa
      · unfold LL at hs
        split_ifs at hs with h
        · have : (s : ℝ) * BB M κ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hB
        · have : (s : ℝ) = M.a := le_antisymm hsa (not_lt.mp h)
          rw [this] at hs
          have := mul_pos hapos hBpos
          linarith
      · rfl
    have : BB M κ < 0 := by
      unfold BB
      rw [hE, mul_zero, zero_div, zero_sub]
      have := M.m_pos_real
      have h1 : 0 < M.A M.a ^ (M.n - 1) := pow_pos (M.A_pos M.ha1.le) _
      exact mul_neg_of_pos_of_neg h1 (neg_neg_of_pos (by positivity))
    linarith
  · have h1 : (M.a - r) * (WW M κ M.a - C0 M κ + M.a * BB M κ) + r * (WW M κ M.a - C0 M κ) = 0 := by
      linear_combination M.a * hr
    have h2 : (M.a - r) * (WW M κ M.a - C0 M κ + M.a * BB M κ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
    have h3 : (r : ℝ) * (WW M κ M.a - C0 M κ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le ha
    have h4 : (r : ℝ) * (WW M κ M.a - C0 M κ) = 0 := by linarith
    have h5 := (mul_eq_zero.mp h4).resolve_left hr0.ne'
    rw [h5, zero_add] at hr
    exact ⟨by linarith, (mul_eq_zero.mp hr).resolve_left (by linarith)⟩

end CompetingLotteries

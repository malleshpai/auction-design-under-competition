import CompetingLotteries.Iron

/-!
# Equality everywhere, and the differential equation

The first-order condition for `SPA(r)` holds with equality at every `r ≥ a` with `0 < H(r) < 1`,
not just almost surely. This uses the ironing lemma. Differentiating it gives the differential
equation that defines `H*`.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}

/-! ### `PP` -/

lemma PP_sub {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    PP M y - PP M x = -((1 / M.m) * ∫ v in x..y, M.A v ^ (M.n - 1) * virt M v) := by
  unfold PP
  rw [← intervalIntegral.integral_add_adjacent_intervals (Aψ_intervalIntegrable hx hy)
    (Aψ_intervalIntegrable hy le_rfl)]
  ring

lemma PP_continuousOn : ContinuousOn (PP M) (Icc 0 1) :=
  continuousOn_const.mul (continuousOn_tail (Aψ_intervalIntegrable zero_le_one le_rfl))

lemma PP_one : PP M 1 = 0 := by simp [PP]

/-- If the pooled revenue between `x` and `y` is positive, then so is `ψ_m` somewhere. -/
lemma exists_psi_pos {x y : ℝ} (hx : M.a ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (h : 0 < ∫ v in x..y, M.A v ^ (M.n - 1) * virt M v) : ∃ t ∈ Ioo x y, 0 < M.psi t := by
  by_contra hcon
  push Not at hcon
  rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo] at h
  refine absurd h (not_lt.mpr (setIntegral_nonpos measurableSet_Ioo fun t ht => ?_))
  have ht' : t ∈ Icc M.a 1 := ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  rw [virt_eq ht']
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (M.A_mem_Icc ht'.2).1 _)
    (mul_nonpos_of_nonneg_of_nonpos (M.hf_pos t ht').le (hcon t ht))

lemma exists_psi_neg_of_integral {x y : ℝ} (hx : M.a ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (h : ∫ v in x..y, M.A v ^ (M.n - 1) * virt M v < 0) : ∃ t ∈ Ioo x y, M.psi t < 0 := by
  by_contra hcon
  push Not at hcon
  rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo] at h
  refine absurd h (not_lt.mpr (setIntegral_nonneg measurableSet_Ioo fun t ht => ?_))
  have ht' : t ∈ Icc M.a 1 := ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  rw [virt_eq ht']
  exact mul_nonneg (pow_nonneg (M.A_mem_Icc ht'.2).1 _)
    (mul_nonneg (M.hf_pos t ht').le (hcon t ht))

/-- If `PP` is maximal at `y` among reserves above `y`, then `ψ_m(y) ≥ 0`. -/
lemma psi_nonneg_of_max {y : ℝ} (hay : M.a ≤ y) (hy1 : y < 1)
    (h : ∀ r ∈ Icc y 1, PP M r ≤ PP M y) : 0 ≤ M.psi y := by
  by_contra hneg
  push Not at hneg
  have hy : y ∈ Icc M.a 1 := ⟨hay, hy1.le⟩
  have hev : ∀ᶠ t in 𝓝[≥] y, virt M t < 0 ∧ t ≤ 1 := by
    have h1 : virt M y < 0 := by
      rw [virt_eq hy]; exact mul_neg_of_pos_of_neg (M.hf_pos y hy) hneg
    have h2 : ∀ᶠ t in 𝓝[Icc M.a 1] y, virt M t < 0 :=
      (virt_continuousOn M y hy).eventually (gt_mem_nhds h1)
    have h3 : Icc y 1 ∈ 𝓝[≥] y := Icc_mem_nhdsGE hy1
    have h4 : 𝓝[≥] y ≤ 𝓝[Icc M.a 1] y :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset h3
        (Icc_subset_Icc_left hay)))
    filter_upwards [h4 h2, h3] with t ht ht'
    exact ⟨ht, ht'.2⟩
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hev
  have hw' : y < w := hw
  have hw1 : w ≤ 1 := (hsub ⟨hw'.le, le_rfl⟩).2
  have h1 : 0 < ∫ v in y..w, -(M.A v ^ (M.n - 1) * virt M v) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Aψ_intervalIntegrable hy1.le hw1).neg (fun t ht => ?_) hw'
    have ht' := hsub ⟨ht.1.le, ht.2.le⟩
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos (M.A_pos ht'.2) _) ht'.1)
  rw [intervalIntegral.integral_neg] at h1
  have h2 := PP_sub (M := M) hy1.le hw1
  have h3 : 0 < 1 / (M.m : ℝ) * -∫ v in y..w, M.A v ^ (M.n - 1) * virt M v :=
    mul_pos (one_div_pos.mpr M.m_pos_real) h1
  linarith [h w ⟨hw'.le, hw1⟩]

/-! ### `TT` and `H` -/

lemma TT_eq {x y : ℝ} (hxy : x ≤ y) (h : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)),
    ¬ (x < (r : ℝ) ∧ (r : ℝ) ≤ y ∧ (r : ℝ) < 1)) : TT M κ x = TT M κ y := by
  unfold TT
  refine integral_congr_ae ?_
  filter_upwards [h] with r hr
  by_cases h1 : (r : ℝ) < 1
  · by_cases h2 : y < (r : ℝ)
    · simp [h1, h2, hxy.trans_lt h2]
    · have h3 : ¬ x < (r : ℝ) := fun h' => hr ⟨h', not_lt.mp h2, h1⟩
      simp [h2, h3]
  · simp [h1]

lemma ae_le_of_resCDF_eq_one {y : ℝ} (hy : resCDF κ y = 1) :
    ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), (r : ℝ) ≤ y := by
  have h := (prob_compl_eq_zero_iff (μ := (κ : Measure (Icc (0 : ℝ) 1))) (measurableSet_res_le y)).mpr
    (by
      unfold resCDF at hy
      rw [measureReal_def] at hy
      exact (ENNReal.toReal_eq_one_iff _).mp hy)
  rw [ae_iff]; exact h

lemma TT_eq_zero {x y : ℝ} (hy : resCDF κ y = 1) (hyx : y ≤ x) : TT M κ x = 0 := by
  unfold TT
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
  filter_upwards [ae_le_of_resCDF_eq_one hy] with r hr
  rw [ite_eq_right]
  exact fun h => by linarith [h.1]

lemma TT_one : TT M κ 1 = 0 := TT_eq_zero (resCDF_one κ) le_rfl

lemma resCDF_continuousAt {y : ℝ}
    (hy : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = y → (κ : Measure (Icc (0 : ℝ) 1)) {s} = 0) :
    ContinuousAt (resCDF κ) y := by
  have hne : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), (r : ℝ) ≠ y := by
    by_cases h : ∃ s : Icc (0 : ℝ) 1, (s : ℝ) = y
    · obtain ⟨s, hs⟩ := h
      have : ∀ᵐ r ∂(κ : Measure (Icc (0 : ℝ) 1)), r ≠ s := by
        rw [ae_iff]; simpa using hy s hs
      filter_upwards [this] with r hr h'
      exact hr (Subtype.ext (h'.trans hs.symm))
    · exact Eventually.of_forall fun r hr => h ⟨r, hr⟩
  have e : resCDF κ = fun v => ∫ r : Icc (0 : ℝ) 1, (if (r : ℝ) ≤ v then (1 : ℝ) else 0)
      ∂(κ : Measure (Icc (0 : ℝ) 1)) := by
    funext v
    have : ∀ r : Icc (0 : ℝ) 1, (if (r : ℝ) ≤ v then (1 : ℝ) else 0) =
        ({r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v}).indicator (fun _ => 1) r := fun r => by
      simp only [indicator, mem_ofPred_eq]
    simp_rw [this]
    rw [integral_indicator_const _ (measurableSet_res_le v), smul_eq_mul, mul_one]
    rfl
  rw [e]
  refine continuousAt_of_dominated (bound := fun _ => 1) (Eventually.of_forall fun v =>
    (Measurable.ite (measurableSet_res_le v) measurable_const measurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun v => Eventually.of_forall fun r => by split_ifs <;> simp)
    (integrable_const _) ?_
  filter_upwards [hne] with r hr
  rcases lt_or_gt_of_ne hr with h | h
  · refine continuousAt_const.congr (f := fun _ => (1 : ℝ)) ?_
    filter_upwards [lt_mem_nhds h] with v hv
    rw [ite_eq_left hv.le]
  · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [gt_mem_nhds h] with v hv
    rw [ite_eq_right (not_le.mpr hv)]

lemma TT_continuousOn {c : ℝ} (hc0 : 0 < resCDF κ c)
    (hna : ∀ y : Icc (0 : ℝ) 1, c < y → (y : ℝ) < 1 → (κ : Measure (Icc (0 : ℝ) 1)) {y} = 0) :
    ContinuousOn (TT M κ) (Icc c 1) := by
  intro y hy
  have hne : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), (r : ℝ) = y → y = c ∨ y = 1 := by
    by_cases h : c < y ∧ y < 1
    · have hy0 : 0 ≤ y := by
        by_contra hcon
        rw [resCDF_neg κ (h.1.trans (not_le.mp hcon))] at hc0
        exact lt_irrefl _ hc0
      have : ∀ᵐ r ∂(κ : Measure (Icc (0 : ℝ) 1)), r ≠ ⟨y, hy0, hy.2⟩ := by
        rw [ae_iff]; simpa using hna ⟨y, hy0, hy.2⟩ h.1 h.2
      filter_upwards [this] with r hr h'
      exact absurd (Subtype.ext h') hr
    · refine Eventually.of_forall fun r _ => ?_
      by_contra hcon
      push Not at hcon
      exact h ⟨lt_of_le_of_ne hy.1 (Ne.symm hcon.1), lt_of_le_of_ne hy.2 hcon.2⟩
  unfold TT
  refine continuousWithinAt_of_dominated (bound := fun _ => 1 / resCDF κ c)
    (Eventually.of_forall fun v => (TT_integrand_measurable v).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv
    refine Eventually.of_forall fun r => ?_
    have hG := GG_mem (M := M) r.2
    split_ifs with h1
    · have h2 := resCDF_mono κ (hv.1.trans h1.1.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hG.1 (hc0.le.trans h2))]
      exact div_le_div₀ zero_le_one hG.2 hc0 h2
    · rw [norm_zero]; positivity
  · filter_upwards [hne] with r hr
    rcases lt_trichotomy (r : ℝ) y with h | h | h
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with v hv
        exact ite_eq_right fun h' => lt_asymm hv h'.1
      · exact ite_eq_right fun h' => lt_asymm h h'.1
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with v hv
        refine ite_eq_right fun h' => ?_
        rcases hr h with h2 | h2
        · linarith [h'.1, hv.1]
        · linarith [h'.2]
      · exact ite_eq_right fun h' => by linarith [h'.1]
    · refine (continuousWithinAt_const
        (b := if (r : ℝ) < 1 then GG M r / resCDF κ r else 0)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h)] with v hv
        simp only [hv, true_and]
      · simp only [h, true_and]

lemma WW_continuousOn {c : ℝ} (hc : 0 ≤ c) (hc0 : 0 < resCDF κ c)
    (hna : ∀ y : Icc (0 : ℝ) 1, c < y → (y : ℝ) < 1 → (κ : Measure (Icc (0 : ℝ) 1)) {y} = 0) :
    ContinuousOn (WW M κ) (Icc c 1) :=
  (PP_continuousOn.mono (Icc_subset_Icc_left hc)).add
    (continuousOn_const.mul (TT_continuousOn hc0 hna))

/-! ### Equality everywhere -/

/-- Below any reserve in `[a, 1]` with `H > 0` there is one at which the condition binds. -/
lemma exists_contact_below (heq : IsEquilibrium M (fun _ => randSPA κ)) (hna : NoAtoms M κ)
    {x : ℝ} (hax : M.a ≤ x) (hH : 0 < resCDF κ x) :
    ∃ c, M.a ≤ c ∧ c ≤ x ∧ 0 < resCDF κ c ∧ WW M κ c = C0 M κ := by
  by_cases hL : Low M κ
  · exact ⟨M.a, le_rfl, hax, hL.pos_a, (low_equalities heq hna hL).1⟩
  have hae := LL_eq_zero heq hna
  obtain ⟨r, hrx, hr, hHr⟩ : ∃ r : Icc (0 : ℝ) 1, (r : ℝ) ≤ x ∧ LL M κ r = 0 ∧ 0 < resCDF κ r := by
    by_contra hcon
    push Not at hcon
    have : (κ : Measure (Icc (0 : ℝ) 1)) {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ x} = 0 :=
      measure_mono_null (t := {r | ¬ (LL M κ r = 0 ∧ 0 < resCDF κ r)})
        (fun r hr h => absurd h.2 (not_lt.mpr (hcon r hr h.1)))
        (ae_iff.mp (hae.and (ae_resCDF_pos κ)))
    unfold resCDF at hH
    rw [measureReal_def, this] at hH
    simp at hH
  have hra : M.a ≤ (r : ℝ) := by
    by_contra h
    rw [resCDF_zero_of_not_low hL (not_le.mp h)] at hHr
    exact lt_irrefl _ hHr
  rw [LL, ite_eq_right (not_lt.mpr hra)] at hr
  exact ⟨r, hra, hrx, hHr, by linarith⟩

lemma contact_a (heq : IsEquilibrium M (fun _ => randSPA κ)) (hna : NoAtoms M κ)
    (hH : 0 < resCDF κ M.a) : WW M κ M.a = C0 M κ := by
  obtain ⟨c, h1, h2, _, h3⟩ := exists_contact_below heq hna le_rfl hH
  rwa [le_antisymm h2 h1] at h3

/-- The first-order condition binds wherever `0 < H < 1`. In a gap, `H` would be constant, so
`ψ_m` would be nondecreasing by the ironing lemma, but then the profit from a reserve in the gap
could not dip below its value at both ends. -/
theorem contact (heq : IsEquilibrium M (fun _ => randSPA κ)) (hna : NoAtoms M κ) {x : ℝ} (hax : M.a ≤ x)
    (hH0 : 0 < resCDF κ x) (hH1 : resCDF κ x < 1) : WW M κ x = C0 M κ := by
  have hx1 : x < 1 := by
    by_contra h
    have := resCDF_mono κ (not_lt.mp h)
    rw [resCDF_one] at this; linarith
  have hae := LL_eq_zero heq hna
  obtain ⟨c, hac, hcx, hHc, hc⟩ := exists_contact_below heq hna hax hH0
  obtain ⟨d, hxd, hd1, hd⟩ : ∃ d, x < d ∧ d ≤ 1 ∧ WW M κ d = C0 M κ := by
    by_contra hcon
    push Not at hcon
    have : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), (r : ℝ) ≤ x := by
      filter_upwards [hae] with r hr
      by_contra h
      push Not at h
      rw [LL, ite_eq_right (not_lt.mpr (hax.trans h.le))] at hr
      exact hcon r h r.2.2 (by linarith)
    have h1 : resCDF κ x = 1 := by
      unfold resCDF
      rw [measureReal_def, (prob_compl_eq_zero_iff (measurableSet_res_le x)).mp (ae_iff.mp this)]
      rfl
    linarith
  by_contra hne
  have hlt : WW M κ x < C0 M κ := lt_of_le_of_ne (spa_high heq hax hx1.le hH0) hne
  have hc0 : 0 ≤ c := M.ha0.trans hac
  have hcont := WW_continuousOn (M := M) hc0 hHc fun y h1 h2 => hna.1 y (hac.trans_lt h1) h2
  -- the gap around `x`
  obtain ⟨y', hy', hmax⟩ : ∃ y', IsGreatest (Icc c x ∩ WW M κ ⁻¹' {C0 M κ}) y' :=
    (isCompact_Icc.of_isClosed_subset ((hcont.mono (Icc_subset_Icc_right hx1.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left).exists_isGreatest ⟨c, ⟨le_rfl, hcx⟩, hc⟩
  obtain ⟨y, hy, hmin⟩ : ∃ y, IsLeast (Icc x d ∩ WW M κ ⁻¹' {C0 M κ}) y :=
    (isCompact_Icc.of_isClosed_subset ((hcont.mono (Icc_subset_Icc hcx hd1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) inter_subset_left).exists_isLeast ⟨d, ⟨hxd.le, le_rfl⟩, hd⟩
  have hWy' : WW M κ y' = C0 M κ := hy'.2
  have hWy : WW M κ y = C0 M κ := hy.2
  have h1 : y' < x := lt_of_le_of_ne hy'.1.2 fun e => hne (e ▸ hWy')
  have h2 : x < y := lt_of_le_of_ne hy.1.1 fun e => hne (e ▸ hWy)
  have hy1 : y ≤ 1 := hy.1.2.trans hd1
  have hay' : M.a ≤ y' := hac.trans hy'.1.1
  have hnull : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)),
      ¬ (y' < (r : ℝ) ∧ (r : ℝ) ≤ y ∧ (r : ℝ) < 1) := by
    have hy0 : 0 ≤ y := M.ha0.trans (hax.trans h2.le)
    have hyne : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), (r : ℝ) = y → y = 1 := by
      rcases hy1.eq_or_lt with h | h
      · exact Eventually.of_forall fun _ _ => h
      · have : ∀ᵐ r ∂(κ : Measure (Icc (0 : ℝ) 1)), r ≠ ⟨y, hy0, hy1⟩ := by
          rw [ae_iff]; simpa using hna.1 ⟨y, hy0, hy1⟩ (hax.trans_lt h2) h
        filter_upwards [this] with r hr h'
        exact absurd (Subtype.ext h') hr
    filter_upwards [hae, hyne] with r hr hr' h
    rw [LL, ite_eq_right (not_lt.mpr (hay'.trans h.1.le))] at hr
    have hWr : WW M κ r = C0 M κ := by linarith
    rcases le_total (r : ℝ) x with h3 | h3
    · exact absurd (hmax ⟨⟨hy'.1.1.trans h.1.le, h3⟩, hWr⟩) (not_le.mpr h.1)
    · have h4 := hmin ⟨⟨h3, h.2.1.trans hy.1.2⟩, hWr⟩
      have h5 := hr' (le_antisymm h.2.1 h4)
      linarith [h.2.2]
  have hT1 : TT M κ y' = TT M κ x := TT_eq h1.le (hnull.mono fun r hr h => hr
    ⟨h.1, h.2.1.trans h2.le, h.2.2⟩)
  have hT2 : TT M κ x = TT M κ y := TT_eq h2.le (hnull.mono fun r hr h => hr
    ⟨h1.trans h.1, h.2⟩)
  unfold WW at hWy' hWy hlt
  rw [hT1] at hWy'
  rw [← hT2] at hWy
  have hHc : ∀ v ∈ Ioo y' y, resCDF κ v = resCDF κ x := by
    have aux : ∀ p q, y' < p → p ≤ q → q < y → resCDF κ p = resCDF κ q := fun p q hp hpq hq => by
      have h5 := resCDF_sub (κ := κ) hpq
      have h6 : (κ : Measure (Icc (0 : ℝ) 1)).real
          {r : Icc (0 : ℝ) 1 | p < (r : ℝ) ∧ (r : ℝ) ≤ q} = 0 := by
        rw [measureReal_eq_zero_iff (by finiteness)]
        refine measure_mono_null (fun r hr => ?_) (ae_iff.mp hnull)
        simp only [mem_ofPred_eq, not_not] at hr ⊢
        exact ⟨hp.trans hr.1, hr.2.trans hq.le, (hr.2.trans_lt hq).trans_le hy1⟩
      linarith
    intro v hv
    rcases le_total v x with h | h
    · exact aux v x hv.1 h h2
    · exact (aux x v h1 h hv.2).symm
  have hmono := ironing heq hay' hy1 hH0 hHc
  have hm := M.m_pos_real
  have hP1 := PP_sub (M := M) (h1.le.trans hx1.le) hx1.le
  have hP2 := PP_sub (M := M) hx1.le hy1
  obtain ⟨t, ht, hψt⟩ := exists_psi_pos (M := M) hay' h1.le hx1.le (by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hm).le hcon
    linarith)
  obtain ⟨t', ht', hψt'⟩ := exists_psi_neg_of_integral (M := M) hax h2.le hy1 (by
    by_contra hcon
    push Not at hcon
    have := mul_nonneg (one_div_pos.mpr hm).le hcon
    linarith)
  linarith [hmono ⟨ht.1, ht.2.trans h2⟩ ⟨h1.trans ht'.1, ht'.2⟩ (ht.2.trans ht'.1).le]

/-! ### The differential equation -/

lemma GG_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : GG M x ≤ GG M y := by
  have hA := M.A_mem_Icc (hxy.trans hy)
  unfold GG
  exact mul_le_mul hxy (pow_le_pow_left₀ hA.1 (A_mono M (hxy.trans hy) hy hxy) _)
    (pow_nonneg hA.1 _) (hx.trans hxy)

/-- Bounds on the increments of `TT`. -/
lemma TT_increment {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy : y < 1) (hH : 0 < resCDF κ x) :
    (TT M κ x - TT M κ y) * resCDF κ x ≤ GG M y * (resCDF κ y - resCDF κ x) ∧
    GG M x * (resCDF κ y - resCDF κ x) ≤ (TT M κ x - TT M κ y) * resCDF κ y := by
  have hHy : 0 < resCDF κ y := hH.trans_le (resCDF_mono κ hxy.le)
  set μ := (κ : Measure (Icc (0 : ℝ) 1)) with hμ
  set S : Set (Icc (0 : ℝ) 1) := {r | x < (r : ℝ) ∧ (r : ℝ) ≤ y} with hS
  have hSm : MeasurableSet S := (measurableSet_lt_res x).inter (measurableSet_res_le y)
  have hi := (TT_integrable (M := M) hH).sub (TT_integrable (M := M) hHy)
  have e : TT M κ x - TT M κ y = ∫ r : Icc (0 : ℝ) 1,
      ((if x < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0) -
        (if y < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0)) ∂μ :=
    (integral_sub (TT_integrable (M := M) hH) (TT_integrable (M := M) hHy)).symm
  have hpt : ∀ r : Icc (0 : ℝ) 1, ((if x < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0) -
        (if y < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0)) =
      S.indicator (fun r => GG M r / resCDF κ r) r := fun r => by
    simp only [indicator, hS, mem_ofPred_eq]
    by_cases h1 : x < (r : ℝ)
    · by_cases h2 : (r : ℝ) ≤ y
      · simp [h1, h2, h2.trans_lt hy, not_lt.mpr h2]
      · simp [h1, h2, not_le.mp h2]
    · have : ¬ y < (r : ℝ) := fun h => h1 (hxy.trans h)
      simp [h1, this]
  have hint : ∀ c : ℝ, ∫ r, S.indicator (fun _ => c) r ∂μ = (resCDF κ y - resCDF κ x) * c := by
    intro c
    rw [integral_indicator_const _ hSm, smul_eq_mul, hμ, hS, resCDF_sub hxy.le]
  have hi' : Integrable (S.indicator (fun r => GG M r / resCDF κ r)) μ :=
    hi.congr (Eventually.of_forall hpt)
  rw [integral_congr_ae (Eventually.of_forall hpt)] at e
  have hup : TT M κ x - TT M κ y ≤ (resCDF κ y - resCDF κ x) * (GG M y / resCDF κ x) := by
    rw [e, ← hint]
    refine integral_mono hi' ((integrable_const _).indicator hSm) fun r => ?_
    by_cases hr : r ∈ S
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      exact div_le_div₀ (GG_mem ⟨hx0.trans hxy.le, hy.le⟩).1
        (GG_mono r.2.1 hr.2 hy.le) hH (resCDF_mono κ hr.1.le)
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]
  have hlo : (resCDF κ y - resCDF κ x) * (GG M x / resCDF κ y) ≤ TT M κ x - TT M κ y := by
    rw [e, ← hint]
    refine integral_mono ((integrable_const _).indicator hSm) hi' fun r => ?_
    by_cases hr : r ∈ S
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      exact div_le_div₀ (GG_mem r.2).1 (GG_mono hx0 hr.1.le r.2.2)
        (hH.trans_le (resCDF_mono κ hr.1.le)) (resCDF_mono κ hr.2)
    · rw [indicator_of_notMem hr, indicator_of_notMem hr]
  constructor
  · have := mul_le_mul_of_nonneg_right hup hH.le
    rwa [mul_assoc, div_mul_cancel₀ _ hH.ne', mul_comm (_ - _) (GG M y)] at this
  · have := mul_le_mul_of_nonneg_right hlo hHy.le
    rwa [mul_assoc, div_mul_cancel₀ _ hHy.ne', mul_comm (_ - _) (GG M x)] at this

lemma GG_pos {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : 0 < GG M x :=
  mul_pos hx (pow_pos (M.A_pos h1) _)

lemma GG_continuousAt {x : ℝ} (hx : x < 1) : ContinuousAt (GG M) x :=
  continuousAt_id.mul ((A_continuousAt M hx).pow _)

lemma PP_hasDerivAt {x : ℝ} (hx : x ∈ Ioo M.a 1) :
    HasDerivAt (PP M) ((1 / M.m) * -(M.A x ^ (M.n - 1) * virt M x)) x := by
  have hc : ContinuousOn (fun v => M.A v ^ (M.n - 1) * virt M v) (Ioo M.a 1) :=
    ((M.A_continuousOn_Iic.mono (show Ioo M.a 1 ⊆ Iic 1 from fun _ h => h.2.le)).pow _).mul
      ((virt_continuousOn M).mono Ioo_subset_Icc_self)
  exact (intervalIntegral.integral_hasDerivAt_left (Aψ_intervalIntegrable hx.2.le le_rfl)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))).const_mul _

/-- **The differential equation** `H' = H · HStarRate`, wherever the condition binds. -/
theorem H_hasDerivAt (hna : NoAtoms M κ) {l u : ℝ} (hal : M.a ≤ l) (hu : u ≤ 1)
    (h : ∀ v ∈ Ioo l u, 0 < resCDF κ v ∧ WW M κ v = C0 M κ) {x : ℝ} (hx : x ∈ Ioo l u) :
    HasDerivAt (resCDF κ) (resCDF κ x * HStarRate M x) x := by
  have hl0 : 0 ≤ l := M.ha0.trans hal
  have hx0 : 0 < x := hl0.trans_lt hx.1
  have hx1 : x < 1 := hx.2.trans_le hu
  have hxa : M.a < x := hal.trans_lt hx.1
  have hk := kc_pos M
  have hHc : ContinuousAt (resCDF κ) x := resCDF_continuousAt fun s hs =>
    hna.1 s (hs ▸ hxa) (hs ▸ hx1)
  -- increments
  have key : ∀ p q, p ∈ Ioo l u → q ∈ Ioo l u → p < q →
      (PP M q - PP M p) / (q - p) * (resCDF κ p / (kc M * GG M q)) ≤
        (resCDF κ q - resCDF κ p) / (q - p) ∧
      (resCDF κ q - resCDF κ p) / (q - p) ≤
        (PP M q - PP M p) / (q - p) * (resCDF κ q / (kc M * GG M p)) := by
    intro p q hp hq hpq
    have hp0 : 0 < p := hl0.trans_lt hp.1
    have hq1 : q < 1 := hq.2.trans_le hu
    obtain ⟨h1, h2⟩ := TT_increment (M := M) hp0.le hpq hq1 (h p hp).1
    have e : PP M q - PP M p = kc M * (TT M κ p - TT M κ q) := by
      have e1 := (h p hp).2
      have e2 := (h q hq).2
      unfold WW at e1 e2; linarith
    have hGp := GG_pos (M := M) hp0 (hpq.trans hq1).le
    have hGq := GG_pos (M := M) (hp0.trans hpq) hq1.le
    have hd : 0 < q - p := sub_pos.mpr hpq
    rw [e]
    constructor
    · rw [show kc M * (TT M κ p - TT M κ q) / (q - p) * (resCDF κ p / (kc M * GG M q)) =
        ((TT M κ p - TT M κ q) * resCDF κ p) / GG M q / (q - p) by field_simp]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hGq).mpr (by linarith)) hd.le
    · rw [show kc M * (TT M κ p - TT M κ q) / (q - p) * (resCDF κ q / (kc M * GG M p)) =
        ((TT M κ p - TT M κ q) * resCDF κ q) / GG M p / (q - p) by field_simp]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hGp).mpr (by linarith)) hd.le
  have hslope : ∀ᶠ y in 𝓝[≠] x,
      slope (PP M) x y * (resCDF κ (min x y) / (kc M * GG M (max x y))) ≤ slope (resCDF κ) x y ∧
      slope (resCDF κ) x y ≤ slope (PP M) x y * (resCDF κ (max x y) / (kc M * GG M (min x y))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)] with y hne hy
    rw [slope_def_field, slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ x from hne) with h1 | h1
    · rw [min_eq_right h1.le, max_eq_left h1.le]
      have := key y x hy hx h1
      rwa [← neg_sub (PP M y), ← neg_sub (resCDF κ y), ← neg_sub y x, neg_div_neg_eq,
        neg_div_neg_eq] at this
    · rw [min_eq_left h1.le, max_eq_right h1.le]
      exact key x y hx hy h1
  have hmin : Tendsto (fun y => min x y) (𝓝[≠] x) (𝓝 x) := by
    have : Tendsto (fun y => min x y) (𝓝 x) (𝓝 (min x x)) := tendsto_const_nhds.min tendsto_id
    rw [min_self] at this; exact this.mono_left nhdsWithin_le_nhds
  have hmax : Tendsto (fun y => max x y) (𝓝[≠] x) (𝓝 x) := by
    have : Tendsto (fun y => max x y) (𝓝 x) (𝓝 (max x x)) := tendsto_const_nhds.max tendsto_id
    rw [max_self] at this; exact this.mono_left nhdsWithin_le_nhds
  have hP := hasDerivAt_iff_tendsto_slope.mp (PP_hasDerivAt (M := M) ⟨hxa, hx1⟩)
  have hG := GG_continuousAt (M := M) hx1
  have hne : kc M * GG M x ≠ 0 := (mul_pos hk (GG_pos hx0 hx1.le)).ne'
  have e : (1 / M.m) * -(M.A x ^ (M.n - 1) * virt M x) * (resCDF κ x / (kc M * GG M x)) =
      resCDF κ x * HStarRate M x := by
    have hA := M.A_pos hx1.le
    have hAn := pow_pos hA (M.n - 1)
    have hm := M.m_pos_real
    have hm1 := M.m_sub_one_pos_real
    have hn1 := M.n_sub_one_pos_real
    have hQ : Q M x = 1 - M.A x := by unfold Q Market.A; ring
    unfold HStarRate GG kc virt
    rw [A_pow_n, hQ]
    field_simp
    ring
  rw [hasDerivAt_iff_tendsto_slope, ← e]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hP.mul ((hHc.tendsto.comp hmin).div ((hG.tendsto.comp hmax).const_mul _) hne))
    (hP.mul ((hHc.tendsto.comp hmax).div ((hG.tendsto.comp hmin).const_mul _) hne))
    (hslope.mono fun _ h => h.1) (hslope.mono fun _ h => h.2)

end CompetingLotteries

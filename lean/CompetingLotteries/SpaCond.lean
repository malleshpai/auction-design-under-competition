import CompetingLotteries.SpaDev

/-!
# Necessary conditions from deviations toward `SPA(r₀)`

`W` and `C0` summarize the first-order condition for `λ = SPA(r₀)`: `spa_high` says `W r₀ ≤ C0` for
`r₀ ≥ a`, and `spa_low` is the condition for reserves below `a`. If `H` has no atoms above `a`, the
conditions hold with equality on average (`avg_LL`), hence almost surely.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))

/-- `(1/m) ∫_r^1 A^(n-1) (v f - (1-F)/m)`. -/
noncomputable def PP (r : ℝ) : ℝ := (1 / M.m) * ∫ v in r..1, M.A v ^ (M.n - 1) * virt M v

/-- `r A(r)^n`. -/
noncomputable def GG (r : ℝ) : ℝ := r * M.A r ^ M.n

/-- `E[1{r₀ < r < 1} r A(r)^n / H(r)]`. -/
noncomputable def TT (r₀ : ℝ) : ℝ := ∫ r : Icc (0 : ℝ) 1,
  (if r₀ < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0) ∂(κ : Measure (Icc (0 : ℝ) 1))

noncomputable def WW (r₀ : ℝ) : ℝ := PP M r₀ + kc M * TT M κ r₀

/-- `E[1{r < 1} r A(r)^n]`. -/
noncomputable def GE : ℝ := ∫ r : Icc (0 : ℝ) 1,
  (if (r : ℝ) < 1 then GG M r else 0) ∂(κ : Measure (Icc (0 : ℝ) 1))

noncomputable def C0 : ℝ :=
  (1 / M.m) * (∫ v in (0 : ℝ)..1, resCDF κ v * (M.A v ^ (M.n - 1) * virt M v)) + kc M * GE M κ

/-- `E[r 1{r ≤ a}]`. -/
noncomputable def EA : ℝ := ∫ r : Icc (0 : ℝ) 1,
  (if (r : ℝ) ≤ M.a then (r : ℝ) else 0) ∂(κ : Measure (Icc (0 : ℝ) 1))

/-- `∫_0^a H`. -/
noncomputable def I0 : ℝ := ∫ t in (0 : ℝ)..M.a, resCDF κ t

/-- The slope of the condition below `a`. -/
noncomputable def BB : ℝ :=
  M.A M.a ^ (M.n - 1) * (kc M * M.A M.a * EA M κ / I0 M κ - 1 / (M.m : ℝ) ^ 2)

variable {M κ}

lemma A_pow_n (v : ℝ) : M.A v ^ M.n = M.A v ^ (M.n - 1) * M.A v := by
  rw [← pow_succ]; congr 1; have := M.hn; omega

lemma GG_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : GG M r ∈ Icc (0 : ℝ) 1 := by
  have hA := M.A_mem_Icc hr.2
  have h1 : 0 ≤ M.A r ^ M.n := pow_nonneg hA.1 _
  exact ⟨mul_nonneg hr.1 h1, (mul_le_of_le_one_left h1 hr.2).trans (pow_le_one₀ hA.1 hA.2)⟩

lemma A_sub_measurable : Measurable (fun r : Icc (0 : ℝ) 1 => M.A r) :=
  (continuousOn_iff_continuous_domRestrict.mp
    (M.A_continuousOn_Iic.mono Icc_subset_Iic_self)).measurable

lemma GG_sub_measurable : Measurable (fun r : Icc (0 : ℝ) 1 => GG M r) :=
  measurable_subtype_coe.mul (A_sub_measurable.pow_const _)

lemma H_sub_measurable : Measurable (fun r : Icc (0 : ℝ) 1 => resCDF κ r) :=
  (resCDF_mono κ).measurable.comp measurable_subtype_coe

lemma measurableSet_lt_res (x : ℝ) : MeasurableSet {r : Icc (0 : ℝ) 1 | x < (r : ℝ)} :=
  measurableSet_lt measurable_const measurable_subtype_coe

lemma measurableSet_res_lt (x : ℝ) : MeasurableSet {r : Icc (0 : ℝ) 1 | (r : ℝ) < x} :=
  measurableSet_lt measurable_subtype_coe measurable_const

lemma TT_integrand_measurable (r₀ : ℝ) : Measurable (fun r : Icc (0 : ℝ) 1 =>
    if r₀ < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0) :=
  Measurable.ite ((measurableSet_lt_res r₀).inter (measurableSet_res_lt 1))
    (GG_sub_measurable.div H_sub_measurable) measurable_const

lemma TT_integrable {r₀ : ℝ} (h : 0 < resCDF κ r₀) : Integrable (fun r : Icc (0 : ℝ) 1 =>
    if r₀ < (r : ℝ) ∧ (r : ℝ) < 1 then GG M r / resCDF κ r else 0)
    (κ : Measure (Icc (0 : ℝ) 1)) := by
  refine Integrable.of_bound (TT_integrand_measurable r₀).aestronglyMeasurable (1 / resCDF κ r₀)
    (Eventually.of_forall fun r => ?_)
  have hG := GG_mem (M := M) r.2
  split_ifs with h1
  · have h2 := resCDF_mono κ h1.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hG.1 (h.le.trans h2))]
    exact div_le_div₀ zero_le_one hG.2 h h2
  · rw [norm_zero]; positivity

lemma GE_integrable : Integrable (fun r : Icc (0 : ℝ) 1 => if (r : ℝ) < 1 then GG M r else 0)
    (κ : Measure (Icc (0 : ℝ) 1)) := by
  refine Integrable.of_bound (Measurable.ite (measurableSet_res_lt 1) GG_sub_measurable
    measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun r => ?_)
  have hG := GG_mem (M := M) r.2
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg hG.1]; exact hG.2
  · rw [norm_zero]; exact zero_le_one

lemma Aψ_intervalIntegrable {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable (fun v => M.A v ^ (M.n - 1) * virt M v) volume x y :=
  (virt_intervalIntegrable M hx hy).continuousOn_mul
    ((M.A_continuousOn_Iic.mono (show uIcc x y ⊆ Iic 1 from
      fun _ ht => ht.2.trans (max_le hx hy))).pow _)

lemma PP_below {r₀ : ℝ} (ha : r₀ ≤ M.a) :
    PP M r₀ = PP M M.a - (M.a - r₀) * (M.A M.a ^ (M.n - 1) / (M.m : ℝ) ^ 2) := by
  have ha1 := M.ha1
  have h1 : r₀ ≤ 1 := ha.trans ha1.le
  unfold PP
  rw [← intervalIntegral.integral_add_adjacent_intervals (Aψ_intervalIntegrable h1 ha1.le)
    (Aψ_intervalIntegrable ha1.le le_rfl)]
  have e4 : ∫ v in r₀..M.a, M.A v ^ (M.n - 1) * virt M v =
      ∫ _v in r₀..M.a, -(M.A M.a ^ (M.n - 1) / M.m) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ y : ℝ, y ≠ M.a := by simp [ae_iff, measure_singleton]
    filter_upwards [hae] with t ht hmem
    rw [uIoc_of_le ha] at hmem
    unfold virt Market.A
    rw [M.hf_below t (lt_of_le_of_ne hmem.2 ht), M.hF_below t hmem.2, M.hF_a]
    ring
  rw [e4, intervalIntegral.integral_const, smul_eq_mul]
  have := M.m_pos_real.ne'
  field_simp; ring

/-- Condition for reserves at or above `a`. -/
theorem spa_high (heq : IsEquilibrium M (fun _ => randSPA κ)) {r₀ : ℝ} (ha : M.a ≤ r₀)
    (h1 : r₀ ≤ 1) (hH : 0 < resCDF κ r₀) : WW M κ r₀ ≤ C0 M κ := by
  have h0 : 0 ≤ r₀ := M.ha0.trans ha
  have ha1 := M.ha1
  obtain ⟨R, hR⟩ := exists_resp M κ (det (SPA r₀ h0 h1)) (Or.inr ⟨1 / resCDF κ r₀,
    (one_le_div hH).mpr (resCDF_le_one κ _), fun v _ => by
      rw [ae_spa]
      split_ifs with h
      · rw [div_mul_eq_mul_div, one_mul]; exact (one_le_div hH).mpr (resCDF_mono κ h)
      · exact mul_nonneg (by positivity) (resCDF_nonneg κ v)⟩)
  let z : Icc (0 : ℝ) 1 → ℝ := fun r => if (r : ℝ) < 1 then
    kc M * M.A r * ((if r₀ < (r : ℝ) then 1 / resCDF κ r else 0) - 1) else 0
  have hk := kc_pos M
  have hzm : Measurable z := Measurable.ite (measurableSet_res_lt 1)
    ((A_sub_measurable.const_mul _).mul ((Measurable.ite (measurableSet_lt_res r₀)
      (measurable_const.div H_sub_measurable) measurable_const).sub measurable_const))
    measurable_const
  have hzb : ∀ r, |z r| ≤ kc M * (1 / resCDF κ r₀ + 1) := by
    intro r
    have hA := M.A_mem_Icc r.2.2
    have hq : (0 : ℝ) < 1 / resCDF κ r₀ := by positivity
    simp only [z]
    split_ifs with h2 h3
    · have h4 := resCDF_mono κ h3.le
      have h5 : 1 / resCDF κ r ≤ 1 / resCDF κ r₀ := one_div_le_one_div_of_le hH h4
      have h6 : 0 ≤ 1 / resCDF κ r := one_div_nonneg.mpr (hH.le.trans h4)
      rw [abs_mul, abs_of_nonneg (mul_nonneg hk.le hA.1)]
      refine mul_le_mul (mul_le_of_le_one_right hk.le hA.2) ?_ (abs_nonneg _) hk.le
      rw [abs_le]; constructor <;> linarith
    · rw [abs_mul, abs_of_nonneg (mul_nonneg hk.le hA.1)]
      refine mul_le_mul (mul_le_of_le_one_right hk.le hA.2) ?_ (abs_nonneg _) hk.le
      rw [zero_sub, abs_neg, abs_one]; linarith
    · rw [abs_zero]; positivity
  have key := R.first_order heq hzm hzb (by
    filter_upwards [ae_resCDF_pos κ] with r hr
    have hr1 := r.2.2
    simp only [z]
    split_ifs with h2 h3
    · have h4 := spa_response M κ h0 h1 R (ha.trans h3.le) h2 hr
        (hR r (ha.trans h3.le) (fun _ => ha.trans_lt h3))
      rwa [ite_eq_left h3] at h4
    · -- reserves below `r₀`
      rcases lt_or_ge M.a (r : ℝ) with har | har
      · have h4 := spa_response M κ h0 h1 R har.le h2 hr (hR r har.le (fun _ => har))
        rwa [ite_eq_right h3] at h4
      · by_cases hL : Low M κ
        · have h4 := R.u_lower_low hL.I_pos har
          have hKp := rateK_pos M ha1.le
          have hI := hL.I_pos
          have e : (∫ t in (0 : ℝ)..M.a, drive M κ (det (SPA r₀ h0 h1)) t) /
              (rateK M M.a * ∫ t in (0 : ℝ)..M.a, resCDF κ t) = kc M * M.A r * (0 - 1) := by
            have hAr : M.A r = M.A M.a := by unfold Market.A; rw [M.hF_below r har, M.hF_a]
            have e1 : ∫ t in (0 : ℝ)..M.a, drive M κ (det (SPA r₀ h0 h1)) t =
                -(M.A M.a ^ (M.n - 1)) * ∫ t in (0 : ℝ)..M.a, resCDF κ t := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr_ae ?_
              have hae : ∀ᵐ y : ℝ, y ≠ M.a := by simp [ae_iff, measure_singleton]
              filter_upwards [hae] with t ht hmem
              rw [uIoc_of_le M.ha0] at hmem
              have hta : t < M.a := lt_of_le_of_ne hmem.2 ht
              rw [drive_spa M κ h0 h1 (hmem.2.trans ha1.le), ite_eq_left (hta.trans_le ha)]
              have : M.A t = M.A M.a := by unfold Market.A; rw [M.hF_below t hmem.2, M.hF_a]
              rw [this]; ring
            rw [e1, hAr, ← rateK_mul_kc M M.a]
            field_simp; ring
          rwa [e] at h4
        · have har' : (r : ℝ) = M.a := by
            refine le_antisymm har (not_lt.mp fun hlt => ?_)
            rw [resCDF_zero_of_not_low hL hlt] at hr; exact lt_irrefl _ hr
          have h4 := spa_response M κ h0 h1 R har'.ge h2 hr
            (hR r har'.ge (fun hL' => absurd hL' hL))
          rwa [ite_eq_right h3] at h4
    · have h4 : (r : ℝ) = 1 := le_antisymm hr1 (not_lt.mp h2)
      rw [h4]; exact Resp.u_lower_one)
  rw [integral_drive_spa] at key
  have e : ∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * z r ∂(κ : Measure (Icc (0 : ℝ) 1)) =
      kc M * TT M κ r₀ - kc M * GE M κ := by
    unfold TT GE
    rw [← mul_sub, ← integral_sub (TT_integrable hH) GE_integrable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [z, GG, A_pow_n]
    by_cases h2 : (r : ℝ) < 1 <;> by_cases h3 : r₀ < (r : ℝ) <;> simp [h2, h3] <;> ring
  rw [e] at key
  unfold WW C0 PP
  linarith

/-- Condition for reserves below `a`, when some are used. -/
theorem spa_low (heq : IsEquilibrium M (fun _ => randSPA κ)) (hL : Low M κ) {r₀ : ℝ}
    (h0 : 0 ≤ r₀) (ha : r₀ ≤ M.a) : WW M κ M.a - C0 M κ + (M.a - r₀) * BB M κ ≤ 0 := by
  have ha1 := M.ha1
  have h1 : r₀ ≤ 1 := ha.trans ha1.le
  have hHa := hL.pos_a
  have hI := hL.I_pos
  have hKp := rateK_pos M ha1.le
  have hk := kc_pos M
  obtain ⟨R, hR⟩ := exists_resp M κ (det (SPA r₀ h0 h1)) (Or.inl hL)
  set ζ : ℝ := kc M * M.A M.a * ((M.a - r₀) / I0 M κ - 1) with hζ
  let z : Icc (0 : ℝ) 1 → ℝ := fun r => if (r : ℝ) ≤ M.a then ζ else if (r : ℝ) < 1 then
    kc M * M.A r * (1 / resCDF κ r - 1) else 0
  have hzm : Measurable z := Measurable.ite (measurableSet_res_le M.a) measurable_const
    (Measurable.ite (measurableSet_res_lt 1)
      ((A_sub_measurable.const_mul _).mul ((measurable_const.div H_sub_measurable).sub
        measurable_const)) measurable_const)
  have hzb : ∀ r, |z r| ≤ |ζ| + kc M * (1 / resCDF κ M.a + 1) := by
    intro r
    have hA := M.A_mem_Icc r.2.2
    have hq : (0 : ℝ) < 1 / resCDF κ M.a := by positivity
    have hq' : 0 ≤ kc M * (1 / resCDF κ M.a + 1) := by positivity
    simp only [z]
    split_ifs with h2 h3
    · linarith
    · have h4 := resCDF_mono κ (not_le.mp h2).le
      have h5 : 1 / resCDF κ r ≤ 1 / resCDF κ M.a := one_div_le_one_div_of_le hHa h4
      have h6 : 0 ≤ 1 / resCDF κ r := one_div_nonneg.mpr (hHa.le.trans h4)
      rw [abs_mul, abs_of_nonneg (mul_nonneg hk.le hA.1)]
      have : kc M * M.A r * |1 / resCDF κ r - 1| ≤ kc M * (1 / resCDF κ M.a + 1) := by
        refine mul_le_mul (mul_le_of_le_one_right hk.le hA.2) ?_ (abs_nonneg _) hk.le
        rw [abs_le]; constructor <;> linarith
      linarith [abs_nonneg ζ]
    · rw [abs_zero]; positivity
  have hDa : ∫ t in (0 : ℝ)..M.a, drive M κ (det (SPA r₀ h0 h1)) t =
      M.A M.a ^ (M.n - 1) * ((M.a - r₀) - I0 M κ) := by
    have hi : ∀ x ≤ 1, ∀ y ≤ 1, IntervalIntegrable (fun t => drive M κ (det (SPA r₀ h0 h1)) t +
        M.A M.a ^ (M.n - 1) * resCDF κ t) volume x y := fun x hx y hy =>
      (drive_intervalIntegrable M κ _ hx hy).add ((resCDF_intervalIntegrable κ x y).const_mul _)
    have hAt : ∀ t ≤ M.a, M.A t = M.A M.a := fun t ht => by
      unfold Market.A; rw [M.hF_below t ht, M.hF_a]
    have e1 : ∫ t in (0 : ℝ)..M.a, (drive M κ (det (SPA r₀ h0 h1)) t +
        M.A M.a ^ (M.n - 1) * resCDF κ t) = (M.a - r₀) * M.A M.a ^ (M.n - 1) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 zero_le_one r₀ h1)
        (hi r₀ h1 M.a ha1.le)]
      have e2 : ∫ t in (0 : ℝ)..r₀, (drive M κ (det (SPA r₀ h0 h1)) t +
          M.A M.a ^ (M.n - 1) * resCDF κ t) = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
        have hae : ∀ᵐ y : ℝ, y ≠ r₀ := by simp [ae_iff, measure_singleton]
        filter_upwards [hae] with t ht hmem
        rw [uIoc_of_le h0] at hmem
        rw [drive_spa M κ h0 h1 (hmem.2.trans h1), ite_eq_left (lt_of_le_of_ne hmem.2 ht),
          hAt t (hmem.2.trans ha)]; ring
      have e3 : ∫ t in r₀..M.a, (drive M κ (det (SPA r₀ h0 h1)) t +
          M.A M.a ^ (M.n - 1) * resCDF κ t) = ∫ _t in r₀..M.a, M.A M.a ^ (M.n - 1) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le ha] at ht
        rw [drive_spa M κ h0 h1 (ht.2.trans ha1.le), ite_eq_right (not_lt.mpr ht.1), hAt t ht.2]
        ring
      rw [e2, e3, intervalIntegral.integral_const, smul_eq_mul, zero_add]
    rw [intervalIntegral.integral_add (drive_intervalIntegrable M κ _ zero_le_one ha1.le)
      ((resCDF_intervalIntegrable κ _ _).const_mul _), intervalIntegral.integral_const_mul] at e1
    unfold I0; linarith
  have key := R.first_order heq hzm hzb (by
    filter_upwards [ae_resCDF_pos κ] with r hr
    have hr1 := r.2.2
    simp only [z]
    split_ifs with h2 h3
    · have h4 := R.u_lower_low hI h2
      have e : (∫ t in (0 : ℝ)..M.a, drive M κ (det (SPA r₀ h0 h1)) t) /
          (rateK M M.a * ∫ t in (0 : ℝ)..M.a, resCDF κ t) = ζ := by
        have hI' : 0 < I0 M κ := hI
        change _ / (rateK M M.a * I0 M κ) = ζ
        rw [hDa, hζ, ← rateK_mul_kc M M.a]
        field_simp
      rwa [e] at h4
    · push Not at h2
      have h4 := spa_response M κ h0 h1 R h2.le h3 hr (hR r h2.le (fun _ => h2))
      rwa [ite_eq_left (ha.trans_lt h2)] at h4
    · have h4 : (r : ℝ) = 1 := le_antisymm hr1 (not_lt.mp h3)
      rw [h4]; exact Resp.u_lower_one)
  rw [integral_drive_spa] at key
  have hEAi : Integrable (fun r : Icc (0 : ℝ) 1 => if (r : ℝ) ≤ M.a then (r : ℝ) else 0)
      (κ : Measure (Icc (0 : ℝ) 1)) := by
    refine Integrable.of_bound (Measurable.ite (measurableSet_res_le M.a) measurable_subtype_coe
      measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun r => ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg r.2.1]; exact r.2.2
    · rw [norm_zero]; exact zero_le_one
  have e : ∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * z r ∂(κ : Measure (Icc (0 : ℝ) 1)) =
      kc M * TT M κ M.a - kc M * GE M κ +
        kc M * M.A M.a ^ M.n * ((M.a - r₀) / I0 M κ) * EA M κ := by
    unfold TT GE EA
    have e1 := integral_add (((TT_integrable (M := M) hHa).sub (GE_integrable (M := M))).const_mul
      (kc M)) (hEAi.const_mul (kc M * M.A M.a ^ M.n * ((M.a - r₀) / I0 M κ)))
    simp only [Pi.sub_apply] at e1
    rw [← mul_sub, ← integral_sub (TT_integrable hHa) GE_integrable, ← integral_const_mul,
      ← integral_const_mul, ← e1]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have hAt : (r : ℝ) ≤ M.a → M.A r = M.A M.a := fun ht => by
      unfold Market.A; rw [M.hF_below r ht, M.hF_a]
    simp only [z, GG, A_pow_n, hζ]
    by_cases h2 : (r : ℝ) ≤ M.a
    · have h3 : (r : ℝ) < 1 := h2.trans_lt ha1
      simp only [h2, h3, not_lt.mpr h2, false_and, ite_true, ite_false, hAt h2]; ring
    · by_cases h3 : (r : ℝ) < 1
      · simp only [h2, h3, not_le.mp h2, true_and, ite_true, ite_false]; ring
      · simp [h2, h3]
  rw [e] at key
  have hP := PP_below (M := M) ha
  unfold PP at hP
  rw [mul_sub, hP] at key
  have hB : (M.a - r₀) * BB M κ = kc M * M.A M.a ^ M.n * ((M.a - r₀) / I0 M κ) * EA M κ -
      (M.a - r₀) * (M.A M.a ^ (M.n - 1) / (M.m : ℝ) ^ 2) := by
    unfold BB; rw [A_pow_n]; ring
  rw [hB]
  unfold WW C0 PP
  linarith

end CompetingLotteries

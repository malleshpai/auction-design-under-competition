import CompetingLotteries.NoAtom

/-!
# The ironing lemma

If no reserve falls in an interval, a seller can pool the buyers in any part of it without
changing any reserve that is actually drawn. To first order the pool leaves traffic unchanged,
so in equilibrium it cannot raise revenue from the buyers who are pooled. This makes `ψ_m`
nondecreasing on the interval.

* `pool_null`: the first-order condition for such a pool.
* `ironing`: Lemma B.6 of the paper.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}

lemma virt_eq {v : ℝ} (hv : v ∈ Icc M.a 1) : virt M v = M.f v * M.psi v := by
  have := Q_sub_vf_eq_neg_f_psi M hv
  unfold Q at this
  unfold virt Market.A; linarith

lemma resCDF_sub {x y : ℝ} (hxy : x ≤ y) :
    (κ : Measure (Icc (0 : ℝ) 1)).real {r : Icc (0 : ℝ) 1 | x < (r : ℝ) ∧ (r : ℝ) ≤ y} =
      resCDF κ y - resCDF κ x := by
  have hm : MeasurableSet {r : Icc (0 : ℝ) 1 | x < (r : ℝ) ∧ (r : ℝ) ≤ y} :=
    (measurableSet_lt_res x).inter (measurableSet_res_le y)
  have e : {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ y} = {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ x} ∪
      {r : Icc (0 : ℝ) 1 | x < (r : ℝ) ∧ (r : ℝ) ≤ y} := by
    ext r
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro h
      rcases le_or_gt (r : ℝ) x with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
    · rintro (h | h)
      · exact h.trans hxy
      · exact h.2
  unfold resCDF
  rw [e, measureReal_union _ hm]
  · ring
  · rw [Set.disjoint_left]
    intro r h1 h2
    exact absurd h2.1 (not_lt.mpr h1)

/-- First-order condition for a pool that contains no reserve. -/
lemma pool_null (heq : IsEquilibrium M (fun _ => randSPA κ)) {α β : ℝ} (haα : M.a ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) (hH : 0 < resCDF κ α)
    (hnull : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), (r : ℝ) < α ∨ β < (r : ℝ)) :
    ∫ v in α..β, (poolAvg M.n (M.A α) (M.A β) - M.A v ^ (M.n - 1)) * virt M v ≤ 0 := by
  have ha0 := M.ha0
  have ha1 := M.ha1
  set lam := poolL κ α β hαβ hβ with hlam
  obtain ⟨R, hR⟩ := exists_resp M κ lam (Or.inr ⟨1, le_rfl, fun v _ => by
    rw [hlam, poolL_res, one_mul]⟩)
  have hDa : ∫ t in (0 : ℝ)..M.a, drive M κ lam t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le ha0] at ht
    simp only
    rw [drive_pool _ _ _ _ (ht.2.trans ha1.le), ite_eq_right]
    exact fun h => by linarith [h.1, ht.2]
  have key := R.first_order heq (z := fun _ => 0) measurable_const (B := 0) (by simp) (by
    filter_upwards [ae_resCDF_pos κ, hnull] with r hr hout
    have hr1 := r.2.2
    rcases hr1.eq_or_lt with hr1' | hr1'
    · rw [hr1']; exact Resp.u_lower_one
    by_cases hra : (r : ℝ) ≤ M.a ∧ Low M κ
    · have h4 := R.u_lower_low hra.2.I_pos hra.1
      rwa [hDa, zero_div] at h4
    · have har : M.a ≤ (r : ℝ) := by
        by_contra hcon
        push Not at hcon
        have hnl : ¬ Low M κ := fun h => hra ⟨hcon.le, h⟩
        rw [resCDF_zero_of_not_low hnl hcon] at hr
        exact lt_irrefl _ hr
      have hlr : Low M κ → M.a < r := fun h => not_le.mp fun h' => hra ⟨h', h⟩
      have hev : ∀ ε > 0, ∀ l : Filter ℝ, l ≤ 𝓝 (r : ℝ) →
          ∀ᶠ v in l, ((0 : ℝ) - ε) * (rateK M v * resCDF κ v) ≤ drive M κ lam v := by
        intro ε hε l hl
        have h3 : ∀ᶠ v in 𝓝 (r : ℝ), ¬ (α < v ∧ v < β) := by
          rcases hout with h | h
          · exact (gt_mem_nhds h).mono fun v hv h' => lt_asymm hv h'.1
          · exact (lt_mem_nhds h).mono fun v hv h' => lt_asymm hv h'.2
        filter_upwards [hl (gt_mem_nhds hr1'), hl h3] with v hv hv'
        have hv1 : v ≤ 1 := le_of_lt hv
        rw [drive_pool _ _ _ _ hv1, ite_eq_right hv']
        have h2 : 0 ≤ ε * (rateK M v * resCDF κ v) :=
          mul_nonneg hε.le (mul_nonneg (rateK_pos M hv1).le (resCDF_nonneg κ v))
        linarith
      refine R.u_lower_lim har hr1' hr (fun ε hε => hev ε hε _ nhdsWithin_le_nhds) ?_
      rcases hR r har hlr with h | ⟨v₀, hv₀, hHv₀⟩
      · exact Or.inl h
      · exact Or.inr ⟨v₀, hv₀, hHv₀, fun ε hε => hev ε hε _ nhdsWithin_le_nhds⟩)
  simp only [mul_zero, integral_zero, zero_add] at key
  have hα1 : α ≤ 1 := hαβ.le.trans hβ
  have hα0 : 0 ≤ α := ha0.trans haα
  have hi : ∀ x ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun v => drive M κ lam v * virt M v) volume x w := fun x hx w hw =>
    (ii_bdd_mul (drive_intervalIntegrable M κ _ zero_le_one le_rfl)
      (fun v hv => Resp.abs_drive_le hv.2) (virt_intervalIntegrable M zero_le_one le_rfl)).mono_set
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hw)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m2 : α ∈ Icc (0 : ℝ) 1 := ⟨hα0, hα1⟩
  have m3 : β ∈ Icc (0 : ℝ) 1 := ⟨hα0.trans hαβ.le, hβ⟩
  have hz1 : ∫ v in (0 : ℝ)..α, drive M κ lam v * virt M v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hα0] at ht
    simp only
    rw [drive_pool _ _ _ _ (ht.2.trans hα1), ite_eq_right (fun h => by linarith [h.1, ht.2]),
      zero_mul]
  have hz2 : ∫ v in β..1, drive M κ lam v * virt M v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hβ] at ht
    simp only
    rw [drive_pool _ _ _ _ ht.2, ite_eq_right (fun h => by linarith [h.2, ht.1]), zero_mul]
  have hz3 : ∫ v in α..β, drive M κ lam v * virt M v = resCDF κ α *
      ∫ v in α..β, (poolAvg M.n (M.A α) (M.A β) - M.A v ^ (M.n - 1)) * virt M v := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hαβ.le,
      intervalIntegral.integral_of_le hαβ.le, ← integral_Ioc_eq_integral_Ioo.symm,
      ← integral_Ioc_eq_integral_Ioo.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [drive_pool _ _ _ _ (ht.2.le.trans hβ), ite_eq_left ⟨ht.1, ht.2⟩, mul_assoc]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 m0 α m2) (hi α m2 1 m1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi α m2 β m3) (hi β m3 1 m1), hz1, hz2,
    zero_add, add_zero, hz3] at key
  have hm : 0 < 1 / (M.m : ℝ) := one_div_pos.mpr M.m_pos_real
  by_contra hcon
  push Not at hcon
  linarith [mul_pos hm (mul_pos hH hcon)]

/-- If marginal revenue falls somewhere on `[p, q]`, then some pool in `[p, q]` raises
revenue. -/
lemma exists_good_pool {p q : ℝ} (hap : M.a < p) (hpq : p < q) (hq : q < 1)
    (hψ : M.psi q < M.psi p) : ∃ α β, p ≤ α ∧ α < β ∧ β ≤ q ∧
      0 < ∫ v in α..β, (poolAvg M.n (M.A α) (M.A β) - M.A v ^ (M.n - 1)) * virt M v := by
  have hm := M.m_pos_real
  have hn := M.n_pos_real
  have hsub : Icc p q ⊆ Ioo M.a 1 := fun v hv => ⟨hap.trans_le hv.1, hv.2.trans_lt hq⟩
  have hsub' : Icc p q ⊆ Icc M.a 1 := hsub.trans Ioo_subset_Icc_self
  have hA' : ∀ v ∈ Icc p q, HasDerivAt M.A (M.f v / M.m) v := fun v hv => by
    have := ((hasDerivAt_const v (1 : ℝ)).sub
      (((hasDerivAt_const v (1 : ℝ)).sub (M.hF_deriv_open v (hsub hv))).div_const (M.m : ℝ)))
    have e : (0 : ℝ) - (0 - M.f v) / M.m = M.f v / M.m := by ring
    rw [e] at this
    exact this
  have hvc : ContinuousOn (virt M) (Ioo M.a 1) := (virt_continuousOn M).mono Ioo_subset_Icc_self
  set Φ : ℝ → ℝ := fun v => ∫ t in p..v, virt M t with hΦ
  have hΦ' : ∀ v ∈ Icc p q, HasDerivAt Φ (virt M v) v := fun v hv =>
    intervalIntegral.integral_hasDerivAt_right
      (virt_intervalIntegrable M (hpq.trans hq).le (hv.2.trans hq.le))
      (hvc.stronglyMeasurableAtFilter isOpen_Ioo v (hsub hv))
      (hvc.continuousAt (isOpen_Ioo.mem_nhds (hsub hv)))
  have hAlt : M.A p < M.A q := M.A_strictMonoOn (hsub' ⟨le_rfl, hpq.le⟩) (hsub' ⟨hpq.le, le_rfl⟩) hpq
  set s : ℝ := Φ q / (M.A q - M.A p) with hs
  set D : ℝ → ℝ := fun v => Φ v - s * (M.A v - M.A p) with hD
  have hDp : D p = 0 := by simp [hD, hΦ]
  have hDq : D q = 0 := by
    have : M.A q - M.A p ≠ 0 := (sub_pos.mpr hAlt).ne'
    simp only [hD, hs]; field_simp; ring
  have hD' : ∀ v ∈ Icc p q, HasDerivAt D (virt M v - s * (M.f v / M.m)) v := fun v hv =>
    (hΦ' v hv).sub (((hA' v hv).sub_const _).const_mul s)
  have hDc : ContinuousOn D (Icc p q) := fun v hv => (hD' v hv).continuousAt.continuousWithinAt
  have hder : ∀ v ∈ Icc p q, virt M v - s * (M.f v / M.m) = M.f v * (M.psi v - s / M.m) :=
    fun v hv => by rw [virt_eq (hsub' hv)]; ring
  have hmp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hmq : q ∈ Icc p q := ⟨hpq.le, le_rfl⟩
  obtain ⟨x, hx, hDx⟩ : ∃ x ∈ Ioo p q, 0 < D x := by
    by_contra hcon
    push Not at hcon
    have h1 : virt M p - s * (M.f p / M.m) ≤ 0 := by
      have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi p) (by simp)).mp
        (hD' p hmp).hasDerivWithinAt
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hpq] with v hv
      rw [slope_def_field, hDp, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hcon v hv) (sub_nonneg.mpr hv.1.le)
    have h2 : 0 ≤ virt M q - s * (M.f q / M.m) := by
      have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio q) (by simp)).mp
        (hD' q hmq).hasDerivWithinAt
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT hpq] with v hv
      rw [slope_def_field, hDq, sub_zero]
      exact div_nonneg_of_nonpos (hcon v hv) (sub_nonpos.mpr hv.2.le)
    rw [hder p hmp] at h1
    rw [hder q hmq] at h2
    have h3 := nonpos_of_mul_nonpos_right h1 (M.hf_pos p (hsub' hmp))
    have h4 := nonneg_of_mul_nonneg_right h2 (M.hf_pos q (hsub' hmq))
    linarith
  -- the component of `{D > 0}` around `x`
  obtain ⟨α, hα, hmax⟩ : ∃ α, IsGreatest (Icc p x ∩ D ⁻¹' Iic 0) α :=
    (isCompact_Icc.of_isClosed_subset ((hDc.mono (Icc_subset_Icc_right hx.2.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) inter_subset_left).exists_isGreatest ⟨p, ⟨le_rfl, hx.1.le⟩, hDp.le⟩
  obtain ⟨β, hβ, hmin⟩ : ∃ β, IsLeast (Icc x q ∩ D ⁻¹' Iic 0) β :=
    (isCompact_Icc.of_isClosed_subset ((hDc.mono (Icc_subset_Icc_left hx.1.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) inter_subset_left).exists_isLeast ⟨q, ⟨hx.2.le, le_rfl⟩, hDq.le⟩
  have hDα : D α ≤ 0 := hα.2
  have hDβ : D β ≤ 0 := hβ.2
  have h1 : α < x := lt_of_le_of_ne hα.1.2 fun e => absurd hDx (not_lt.mpr (e ▸ hDα))
  have h2 : x < β := lt_of_le_of_ne hβ.1.1 fun e => absurd hDx (not_lt.mpr (e ▸ hDβ))
  have hαβ := h1.trans h2
  have hIcc : Icc α β ⊆ Icc p q := Icc_subset_Icc hα.1.1 hβ.1.2
  have hpos : ∀ v ∈ Ioo α β, 0 < D v := fun v hv => by
    by_contra h
    push Not at h
    rcases le_total v x with h3 | h3
    · exact absurd (hmax ⟨⟨hα.1.1.trans hv.1.le, h3⟩, h⟩) (not_le.mpr hv.1)
    · exact absurd (hmin ⟨⟨h3, hv.2.le.trans hβ.1.2⟩, h⟩) (not_le.mpr hv.2)
  have hmα : α ∈ Icc p q := hIcc ⟨le_rfl, hαβ.le⟩
  have hmβ : β ∈ Icc p q := hIcc ⟨hαβ.le, le_rfl⟩
  have hDα0 : D α = 0 := le_antisymm hDα <| by
    refine ge_of_tendsto ((hD' α hmα).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi α))) ?_
    filter_upwards [Ioo_mem_nhdsGT hαβ] with v hv
    exact (hpos v hv).le
  have hDβ0 : D β = 0 := le_antisymm hDβ <| by
    refine ge_of_tendsto ((hD' β hmβ).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio β))) ?_
    filter_upwards [Ioo_mem_nhdsLT hαβ] with v hv
    exact (hpos v hv).le
  refine ⟨α, β, hα.1.1, hαβ, hβ.1.2, ?_⟩
  -- integrate by parts
  set c := poolAvg M.n (M.A α) (M.A β) with hc
  have hcA : c * (M.A β - M.A α) = (M.A β ^ M.n - M.A α ^ M.n) / M.n :=
    poolAvg_mul_sub (by have := M.hn; omega) _ _
  let K : ℝ → ℝ := fun v => (c - M.A v ^ (M.n - 1)) * D v + s * (c * M.A v - M.A v ^ M.n / M.n)
  let g : ℝ → ℝ := fun v => ((M.n - 1 : ℕ) : ℝ) * M.A v ^ (M.n - 1 - 1) * (M.f v / M.m) * D v
  have hK' : ∀ v ∈ Icc α β, HasDerivAt K ((c - M.A v ^ (M.n - 1)) * virt M v - g v) v := by
    intro v hv
    have h3 := hA' v (hIcc hv)
    have h4 := (((hasDerivAt_const v c).sub (h3.pow (M.n - 1))).mul (hD' v (hIcc hv))).add
      (((h3.const_mul c).sub ((h3.pow M.n).div_const (M.n : ℝ))).const_mul s)
    refine h4.congr_deriv ?_
    have e : ((fun _ => c : ℝ → ℝ) - M.A ^ (M.n - 1)) v = c - M.A v ^ (M.n - 1) := rfl
    rw [e]
    simp only [g]
    field_simp
    ring
  have hAc : ContinuousOn M.A (Icc α β) := fun v hv => (hA' v (hIcc hv)).continuousAt.continuousWithinAt
  have hfc : ContinuousOn M.f (Icc α β) := M.hf_cont.mono (hIcc.trans hsub')
  have hvc' : ContinuousOn (virt M) (Icc α β) := (virt_continuousOn M).mono (hIcc.trans hsub')
  have hgc : ContinuousOn g (Icc α β) :=
    ((continuousOn_const.mul (hAc.pow _)).mul (hfc.div_const _)).mul (hDc.mono hIcc)
  have hhc : ContinuousOn (fun v => (c - M.A v ^ (M.n - 1)) * virt M v) (Icc α β) :=
    (continuousOn_const.sub (hAc.pow _)).mul hvc'
  have hu : uIcc α β = Icc α β := uIcc_of_le hαβ.le
  have hgi : IntervalIntegrable g volume α β := (hu ▸ hgc).intervalIntegrable
  have hhi : IntervalIntegrable (fun v => (c - M.A v ^ (M.n - 1)) * virt M v) volume α β :=
    (hu ▸ hhc).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => hK' v (hu ▸ hv))
    (hhi.sub hgi)
  have hK0 : K β - K α = 0 := by
    simp only [K, hDα0, hDβ0]
    have : s * (c * M.A β - M.A β ^ M.n / M.n) - s * (c * M.A α - M.A α ^ M.n / M.n) =
      s * (c * (M.A β - M.A α) - (M.A β ^ M.n - M.A α ^ M.n) / M.n) := by ring
    rw [mul_zero, mul_zero, zero_add, zero_add, this, hcA, sub_self, mul_zero]
  rw [intervalIntegral.integral_sub hhi hgi, hK0] at hftc
  have hg : 0 < ∫ v in α..β, g v := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hgi (fun v hv => ?_) hαβ
    have hv' := hsub' (hIcc ⟨hv.1.le, hv.2.le⟩)
    have hn1 : (0 : ℝ) < ((M.n - 1 : ℕ) : ℝ) := by
      have := M.hn; exact_mod_cast (by omega : 0 < M.n - 1)
    exact mul_pos (mul_pos (mul_pos hn1 (pow_pos (M.A_pos hv'.2) _))
      (div_pos (M.hf_pos v hv') hm)) (hpos v hv)
  linarith

/-- **Lemma B.6.** Let `SPA(H)^m` be an equilibrium. If `H` is positive and constant on an interval
in `[a, 1]`, then `ψ_m` is nondecreasing on that interval. -/
theorem ironing (heq : IsEquilibrium M (fun _ => randSPA κ)) {j₀ j₁ h : ℝ} (ha : M.a ≤ j₀)
    (hj : j₁ ≤ 1) (hh : 0 < h) (hH : ∀ v ∈ Ioo j₀ j₁, resCDF κ v = h) :
    MonotoneOn M.psi (Ioo j₀ j₁) := by
  intro p hp q hq hpq
  rcases hpq.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨α, β, h1, h2, h3, h4⟩ := exists_good_pool (ha.trans_lt hp.1) hlt (hq.2.trans_le hj) hcon
  have hα : α ∈ Ioo j₀ j₁ := ⟨hp.1.trans_le h1, h2.trans_le h3 |>.trans hq.2⟩
  obtain ⟨w, hw⟩ := exists_between hp.1
  have hwJ : w ∈ Ioo j₀ j₁ := ⟨hw.1, hw.2.trans hp.2⟩
  have hβ : β ∈ Ioo j₀ j₁ := ⟨hα.1.trans h2, h3.trans_lt hq.2⟩
  have hnull : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), (r : ℝ) < α ∨ β < (r : ℝ) := by
    have h5 := resCDF_sub (κ := κ) (hw.2.le.trans (h1.trans h2.le))
    rw [hH w hwJ, hH β hβ, sub_self, measureReal_eq_zero_iff (by finiteness)] at h5
    rw [ae_iff]
    refine measure_mono_null (fun r hr => ?_) h5
    simp only [mem_ofPred_eq, not_or, not_lt] at hr ⊢
    exact ⟨hw.2.trans_le (h1.trans hr.1), hr.2⟩
  exact absurd (pool_null heq (ha.trans hα.1.le) h2 (hβ.2.le.trans hj) (hH α hα ▸ hh) hnull)
    (not_le.mpr h4)

end CompetingLotteries

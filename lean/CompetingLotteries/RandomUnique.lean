import CompetingLotteries.Uniqueness

/-!
# Lemma A.4 when no seller pools: random reserves pin down revenue

`random_unique`: if every seller `j` draws the reserve from some distribution `H_j`, where the
`H_j` may all differ, then every seller's distribution of bids, wherever `H_j > 0`, and every
seller's revenue are the same in all continuations.

The proof is the one of Lemma A.2. Buyers move to where they are better off, so `∑_j ∫ S_j dD_j` is
nonnegative, where `S_j` and `D_j` are the differences in surplus and in the distribution of bids.
Integrating by parts, it is also at most zero, because more competition makes a seller less
attractive.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable {M : Market}

lemma sum_mul_sub_nonneg {ι : Type*} [Fintype ι] {p p' s s' : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp' : ∀ j, 0 ≤ p' j) (h1 : ∑ j, p j = 1) (h1' : ∑ j, p' j = 1)
    (h : ∀ j k, 0 < p j → s k ≤ s j) (h' : ∀ j k, 0 < p' j → s' k ≤ s' j) :
    0 ≤ ∑ j, (s' j - s j) * (p' j - p j) := by
  have key : ∀ {q r t : ι → ℝ}, (∀ j, 0 ≤ q j) → (∀ j, 0 ≤ r j) → ∑ j, q j = 1 → ∑ j, r j = 1 →
      (∀ j k, 0 < q j → t k ≤ t j) → ∑ j, t j * r j ≤ ∑ j, t j * q j := by
    intro q r t hq hr hq1 hr1 hopt
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra hcon
      push Not at hcon
      have : ∑ j, q j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hcon j) (hq j)
      rw [this] at hq1; exact zero_ne_one hq1
    have e : ∑ j, t j * q j = t i := by
      have : ∀ j ∈ Finset.univ, t j * q j = t i * q j := fun j _ => by
        rcases (hq j).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, mul_zero]
        · rw [le_antisymm (hopt i j hi) (hopt j i h0)]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hq1, mul_one]
    rw [e, ← mul_one (t i), ← hr1, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hopt i j hi) (hr j)
  have e : ∑ j, (s' j - s j) * (p' j - p j) =
      (∑ j, s' j * p' j - ∑ j, s' j * p j) + (∑ j, s j * p j - ∑ j, s j * p' j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  linarith [key hp' hp h1' h1 h', key hp hp' h1 h1' h]

/-- Bids at seller `j` have the same distribution in all continuations, wherever `H_j > 0`. -/
theorem random_effDist_unique (κs : Fin M.m → ProbabilityMeasure (Icc (0 : ℝ) 1))
    {θ θ' : VisitStrategy M} (hθ : IsSRL M (fun j => randSPA (κs j)) θ)
    (hθ' : IsSRL M (fun j => randSPA (κs j)) θ') (j : Fin M.m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hH : 0 < resCDF (κs j) v) : effDist M θ j v = effDist M θ' j v := by
  have ha0 := M.ha0
  have ha1 := M.ha1.le
  let x : VisitStrategy M → Fin M.m → ℝ → ℝ := fun θ j => rrAlloc M (resCDF (κs j)) (effDist M θ j)
  let y : Fin M.m → ℝ → ℝ := fun j v => x θ' j v - x θ j v
  let g : Fin M.m → ℝ → ℝ := fun j v => θ'.θ j v * M.f v - θ.θ j v * M.f v
  have hxi : ∀ (θ : VisitStrategy M) j {p q : ℝ}, p ≤ 1 → q ≤ 1 →
      IntervalIntegrable (x θ j) volume p q := fun θ j p q hp hq =>
    rrAlloc_intervalIntegrable M (κs j) (effDist_continuousOn θ j) hp hq
  have hyi : ∀ j {p q : ℝ}, p ≤ 1 → q ≤ 1 → IntervalIntegrable (y j) volume p q :=
    fun j p q hp hq => (hxi θ' j hp hq).sub (hxi θ j hp hq)
  have hgi : ∀ j {p q : ℝ}, p ≤ 1 → q ≤ 1 → IntervalIntegrable (g j) volume p q :=
    fun j p q hp hq => (θ'.mul_f_intervalIntegrable j hp hq).sub (θ.mul_f_intervalIntegrable j hp hq)
  -- integrate by parts
  let G : Fin M.m → ℝ → ℝ := fun j v =>
    y j v * (effDist M θ' j v - effDist M θ j v)
  have hibp : ∀ j, ∫ v in (0 : ℝ)..1, (∫ u in (0 : ℝ)..v, y j u) * g j v =
      -∫ v in (0 : ℝ)..1, G j v := by
    intro j
    rw [integral_integral_mul_swap zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hyi j zero_le_one le_rfl))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hgi j zero_le_one le_rfl)),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le zero_le_one] at hv
    simp only [G, g]
    rw [intervalIntegral.integral_sub (θ'.mul_f_intervalIntegrable j hv.2 le_rfl)
      (θ.mul_f_intervalIntegrable j hv.2 le_rfl)]
    unfold effDist; ring
  have hGnn : ∀ j, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ G j v := by
    intro j v hv
    have h1 := effDist_nonneg θ j hv.2
    have h2 := effDist_nonneg θ' j hv.2
    have h3 := resCDF_nonneg (κs j) v
    simp only [G, y, x, rrAlloc]
    rw [← mul_sub, mul_assoc]
    refine mul_nonneg h3 ?_
    rcases le_total (effDist M θ j v) (effDist M θ' j v) with h | h
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h1 h _)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ h2 h _))
        (sub_nonpos.mpr h)
  have hFc : ∀ (θ : VisitStrategy M) j, ContinuousOn (effDist M θ j) (Icc 0 1) := fun θ j =>
    (effDist_continuousOn θ j).mono Icc_subset_Iic_self
  have hGi : ∀ j, IntervalIntegrable (G j) volume 0 1 := fun j =>
    (hyi j zero_le_one le_rfl).mul_continuousOn (by
      rw [uIcc_of_le zero_le_one]; exact (hFc θ' j).sub (hFc θ j))
  -- buyers move to where they are better off
  have hSgi : ∀ j, IntervalIntegrable (fun v => (∫ u in (0 : ℝ)..v, y j u) * g j v) volume 0 1 :=
    fun j => (hgi j zero_le_one le_rfl).continuousOn_mul (by
      rw [uIcc_of_le zero_le_one]
      exact intervalIntegral.continuousOn_primitive_interval'
        (hyi j zero_le_one le_rfl) (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
        |>.mono (by rw [uIcc_of_le zero_le_one]))
  have hsum : 0 ≤ ∑ j, ∫ v in (0 : ℝ)..1, (∫ u in (0 : ℝ)..v, y j u) * g j v := by
    rw [← intervalIntegral.integral_finsetSum fun j _ => hSgi j]
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    have h1 := (ae_restrict_iff' measurableSet_Icc).mp hθ
    have h2 := (ae_restrict_iff' measurableSet_Icc).mp hθ'
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h1, h2] with v hv hv' hmem
    simp only [Pi.zero_apply]
    by_cases hva : v < M.a
    · refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_).symm
      simp only [g]; rw [M.hf_below v hva]; ring
    · have hm : v ∈ Icc M.a 1 := ⟨not_lt.mp hva, hmem.2⟩
      have h3 := sum_mul_sub_nonneg (fun j => θ.hnonneg j v) (fun j => θ'.hnonneg j v)
        (θ.hsum v hm) (θ'.hsum v hm) (hv hm) (hv' hm)
      have e : ∑ j, (∫ u in (0 : ℝ)..v, y j u) * g j v =
          (∑ j, (lSurplus M (randSPA (κs j)) (effDist M θ' j) v -
            lSurplus M (randSPA (κs j)) (effDist M θ j) v) * (θ'.θ j v - θ.θ j v)) * M.f v := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lSurplus_randSPA M (κs j) (vs_effDist_monotoneOn θ' j) hmem.2,
          lSurplus_randSPA M (κs j) (vs_effDist_monotoneOn θ j) hmem.2]
        simp only [y, g]
        rw [intervalIntegral.integral_sub (hxi θ' j zero_le_one hmem.2) (hxi θ j zero_le_one hmem.2)]
        simp only [x, rrSurplus]; ring
      rw [e]
      exact mul_nonneg h3 (M.f_nonneg_Iic hmem.2)
  simp_rw [hibp] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  have hI : ∀ j, 0 ≤ ∫ v in (0 : ℝ)..1, G j v := fun j =>
    intervalIntegral.integral_nonneg zero_le_one (hGnn j)
  have hIj : ∫ v in (0 : ℝ)..1, G j v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hI j).mp
      (le_antisymm (by linarith) (Finset.sum_nonneg fun j _ => hI j)) j (Finset.mem_univ j)
  -- so the distributions agree almost everywhere above `v`
  rcases hv.2.eq_or_lt with h1 | hv1
  · rw [h1, vs_effDist_one, vs_effDist_one]
  have hae : ∀ᵐ u : ℝ, u ∈ Ioo v 1 → effDist M θ j u = effDist M θ' j u := by
    rw [intervalIntegral.integral_of_le zero_le_one] at hIj
    have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun u hu => hGnn j u ⟨hu.1.le, hu.2⟩) (hGi j).1).mp hIj
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h0
    filter_upwards [h0] with u hu hmem
    have hu01 : u ∈ Ioc (0 : ℝ) 1 := ⟨hv.1.trans_lt hmem.1, hmem.2.le⟩
    have h2 := hu hu01
    have hHu : 0 < resCDF (κs j) u := hH.trans_le (resCDF_mono _ hmem.1.le)
    have h3 := effDist_nonneg θ j hu01.2
    have h4 := effDist_nonneg θ' j hu01.2
    simp only [G, y, x, rrAlloc, Pi.zero_apply] at h2
    rw [← mul_sub, mul_assoc] at h2
    have h5 := (mul_eq_zero.mp h2).resolve_left hHu.ne'
    have hn : M.n - 1 ≠ 0 := by have := M.hn; omega
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact ((pow_left_inj₀ h4 h3 hn).mp (sub_eq_zero.mp h6)).symm
    · exact (sub_eq_zero.mp h6).symm
  by_contra hne
  have hcont : ContinuousWithinAt (fun u => effDist M θ j u - effDist M θ' j u) (Ioo v 1) v :=
    (((hFc θ j).sub (hFc θ' j)) v hv).mono fun u hu => ⟨hv.1.trans hu.1.le, hu.2.le⟩
  have hev : ∀ᶠ u in 𝓝[Ioo v 1] v, effDist M θ j u - effDist M θ' j u ≠ 0 :=
    hcont.eventually_ne (sub_ne_zero.mpr hne)
  rw [nhdsWithin_Ioo_eq_nhdsGT hv1] at hev
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  have hw' : v < min w 1 := lt_min hw hv1
  have hnull : volume (Ioo v (min w 1)) = 0 :=
    measure_mono_null (fun u hu => by
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
      exact ⟨⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩, fun h => hsub
        ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩ (sub_eq_zero.mpr h)⟩) (ae_iff.mp hae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-- **Lemma A.4 for random reserves.** If every seller draws the reserve at random, from
distributions that may differ, then every seller's revenue is the same in all continuations. -/
theorem random_unique (κs : Fin M.m → ProbabilityMeasure (Icc (0 : ℝ) 1))
    {θ θ' : VisitStrategy M} (hθ : IsSRL M (fun j => randSPA (κs j)) θ)
    (hθ' : IsSRL M (fun j => randSPA (κs j)) θ') (j : Fin M.m) :
    lSellerRev M (randSPA (κs j)) θ j = lSellerRev M (randSPA (κs j)) θ' j := by
  have hF := fun {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) => random_effDist_unique κs hθ hθ' j hv
  obtain ⟨b, hb0, hb1, hbz, hbpos⟩ := exists_base (κs j)
  have hx : ∀ v ∈ Icc (0 : ℝ) 1, rrAlloc M (resCDF (κs j)) (effDist M θ j) v =
      rrAlloc M (resCDF (κs j)) (effDist M θ' j) v := by
    intro v hv
    unfold rrAlloc
    rcases (resCDF_nonneg (κs j) v).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [hF hv h]
  have hs : ∀ v ∈ Icc (0 : ℝ) 1, rrSurplus M (resCDF (κs j)) (effDist M θ j) v =
      rrSurplus M (resCDF (κs j)) (effDist M θ' j) v := by
    intro v hv
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hv.1] at hu
    exact hx u ⟨hu.1, hu.2.trans hv.2⟩
  rw [lSellerRev_randSPA, lSellerRev_randSPA]
  unfold rrSellerRev
  congr 1
  -- visits agree above the lowest reserve
  have hvis : ∀ᵐ v : ℝ, v ∈ Ioo (max b M.a) 1 → θ.θ j v * M.f v = θ'.θ j v * M.f v := by
    rcases le_or_gt 1 (max b M.a) with h | h
    · exact Eventually.of_forall fun v hv => absurd (hv.1.trans hv.2) (not_lt.mpr h)
    have hc1 : max b M.a ≤ 1 := h.le
    have hi : IntervalIntegrable (fun t => θ.θ j t * M.f t - θ'.θ j t * M.f t) volume
        (max b M.a) 1 :=
      (θ.mul_f_intervalIntegrable j hc1 le_rfl).sub (θ'.mul_f_intervalIntegrable j hc1 le_rfl)
    have hcont : ContinuousOn (fun v => effDist M θ j v - effDist M θ' j v) (Icc (max b M.a) 1) :=
      ((effDist_continuousOn θ j).sub (effDist_continuousOn θ' j)).mono Icc_subset_Iic_self
    have heq0 : ∀ v ∈ Icc (max b M.a) 1, effDist M θ j v - effDist M θ' j v = 0 := by
      have h1 : ∀ v ∈ Ioc (max b M.a) 1, effDist M θ j v - effDist M θ' j v = 0 := fun v hv =>
        sub_eq_zero.mpr (hF ⟨(M.ha0.trans (le_max_right _ _)).trans hv.1.le, hv.2⟩
          (hbpos v ((le_max_left _ _).trans_lt hv.1)))
      intro v hv
      rcases hv.1.eq_or_lt with h2 | h2
      · have hne : (𝓝[Ioc (max b M.a) 1] v).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h.ne]; exact hv
        exact tendsto_nhds_unique ((hcont v hv).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self))
          (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu => (h1 u hu).symm))
      · exact h1 v ⟨h2, hv.2⟩
    have h0 := ae_eq_zero_of_forall_integral_eq_zero hc1 hi fun x hx' => by
      rw [intervalIntegral.integral_sub (θ.mul_f_intervalIntegrable j hc1 hx'.2)
        (θ'.mul_f_intervalIntegrable j hc1 hx'.2), ← effDist_sub θ j hc1 hx'.2,
        ← effDist_sub θ' j hc1 hx'.2]
      linarith [heq0 x hx', heq0 _ ⟨le_rfl, hc1⟩]
    have h0' := (ae_restrict_iff' measurableSet_Icc).mp h0
    filter_upwards [h0'] with v hv hmem
    exact sub_eq_zero.mp (hv ⟨hmem.1.le, hmem.2.le⟩)
  rw [intervalIntegral.integral_of_le M.ha1.le, intervalIntegral.integral_of_le M.ha1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hneb : ∀ᵐ v : ℝ, v ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hvis, hneb] with v hv hvb hmem
  have h01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hmem.1.le, hmem.2.le⟩
  have hp : rrPayment M (resCDF (κs j)) (effDist M θ j) v =
      rrPayment M (resCDF (κs j)) (effDist M θ' j) v := by
    unfold rrPayment; rw [hx v h01, hs v h01]
  rw [hp, mul_assoc, mul_assoc]
  rcases lt_or_gt_of_ne hvb with h | h
  · have hz : rrPayment M (resCDF (κs j)) (effDist M θ' j) v = 0 := by
      unfold rrPayment rrSurplus
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      · unfold rrAlloc; rw [hbz v h]; ring
      · intro u hu
        rw [uIcc_of_le h01.1] at hu
        simp only [rrAlloc]; rw [hbz u (hu.2.trans_lt h), zero_mul]
    rw [hz, zero_mul, zero_mul]
  · rw [hv ⟨max_lt h hmem.1, hmem.2⟩]

/-! ### Reserves with a given distribution function -/

/-- Every distribution function on `[0, 1]` is that of some random reserve. -/
theorem exists_resCDF {G : ℝ → ℝ} (hmono : Monotone G)
    (hright : ∀ v, ContinuousWithinAt G (Ici v) v) (h0 : ∀ v < 0, G v = 0)
    (h1 : ∀ v, 1 ≤ v → G v = 1) : ∃ κ : ProbabilityMeasure (Icc (0 : ℝ) 1), resCDF κ = G := by
  let S : StieltjesFunction ℝ := ⟨G, hmono, hright⟩
  have hbot : Tendsto S atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun v hv => (h0 v hv).symm)
  have htop : Tendsto S atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun v hv => (h1 v hv).symm)
  have hP := S.isProbabilityMeasure hbot htop
  have hG0 : ∀ v, 0 ≤ G v := fun v => by
    rcases lt_or_ge v 0 with h | h
    · rw [h0 v h]
    · rw [← h0 (-1) (by norm_num)]; exact hmono (by linarith)
  refine ⟨⟨S.measure.map (projIcc 0 1 zero_le_one), by infer_instance⟩, funext fun v => ?_⟩
  have hset : MeasurableSet {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v} :=
    measurableSet_le measurable_subtype_coe measurable_const
  unfold resCDF
  change (S.measure.map (projIcc 0 1 zero_le_one)).real _ = _
  rw [map_measureReal_apply continuous_projIcc.measurable hset]
  rcases lt_or_ge v 0 with hv0 | hv0
  · have : projIcc (0 : ℝ) 1 zero_le_one ⁻¹' {r | (r : ℝ) ≤ v} = ∅ := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hv0.trans_le (projIcc (0 : ℝ) 1 zero_le_one x).2.1
    rw [this, measureReal_empty, h0 v hv0]
  · rcases le_or_gt 1 v with hv1 | hv1
    · have : projIcc (0 : ℝ) 1 zero_le_one ⁻¹' {r | (r : ℝ) ≤ v} = univ := by
        ext x; simp only [mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
        exact (projIcc (0 : ℝ) 1 zero_le_one x).2.2.trans hv1
      rw [this, probReal_univ, h1 v hv1]
    · have : projIcc (0 : ℝ) 1 zero_le_one ⁻¹' {r | (r : ℝ) ≤ v} = Iic v := by
        ext x
        simp only [mem_preimage, mem_ofPred_eq, mem_Iic, coe_projIcc]
        constructor
        · intro h
          rcases min_le_iff.mp ((le_max_right _ _).trans h) with h | h
          · linarith
          · exact h
        · exact fun h => max_le hv0 ((min_le_right _ _).trans h)
      rw [this, measureReal_def, StieltjesFunction.measure_Iic _ hbot, sub_zero,
        ENNReal.toReal_ofReal]
      exact hG0 v

end CompetingLotteries

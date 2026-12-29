import CompetingLotteries.Local
import Mathlib.Probability.CDF

/-!
# Deviations toward `SPA(r₀)`

The first-order condition for `λ = SPA(r₀)`, i.e. a small weight on another reserve.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

section CDF

variable (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))

lemma resCDF_neg {v : ℝ} (hv : v < 0) : resCDF κ v = 0 := by
  unfold resCDF
  have : {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hv.trans_le r.2.1
  rw [this, measureReal_empty]

lemma resCDF_rightCont (v : ℝ) : Tendsto (resCDF κ) (𝓝[>] v) (𝓝 (resCDF κ v)) := by
  have : IsProbabilityMeasure (Measure.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) κ) :=
    inferInstance
  have e : resCDF κ = ProbabilityTheory.cdf (Measure.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) κ) := by
    funext w
    rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply measurable_subtype_coe measurableSet_Iic]
    rfl
  rw [e]
  exact ((ProbabilityTheory.cdf _).right_continuous v).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

lemma exists_base : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ (∀ v < b, resCDF κ v = 0) ∧
    ∀ v, b < v → 0 < resCDF κ v := by
  set s : Set ℝ := {v | 0 < resCDF κ v} with hs
  have h1 : (1 : ℝ) ∈ s := by simp only [hs, mem_ofPred_eq, resCDF_one]; exact one_pos
  have hbd : ∀ v ∈ s, 0 ≤ v := fun v hv => by
    by_contra h
    simp only [hs, mem_ofPred_eq, resCDF_neg κ (not_le.mp h)] at hv
    exact lt_irrefl _ hv
  refine ⟨sInf s, le_csInf ⟨1, h1⟩ hbd, csInf_le ⟨0, hbd⟩ h1, fun v hv => ?_, fun v hv => ?_⟩
  · exact le_antisymm (not_lt.mp fun h => notMem_of_lt_csInf hv ⟨0, hbd⟩ h) (resCDF_nonneg κ v)
  · obtain ⟨w, hw, hwv⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ hv
    exact lt_of_lt_of_le hw (resCDF_mono κ hwv.le)

end CDF

namespace Resp

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  (R : Resp M κ lam)

include R

/-- `u_lower` with limits. -/
lemma u_lower_lim {r z : ℝ} (hra : M.a ≤ r) (hr1 : r < 1) (hHr : 0 < resCDF κ r)
    (hright : ∀ ε > 0, ∀ᶠ v in 𝓝[>] r, (z - ε) * (rateK M v * resCDF κ v) ≤ drive M κ lam v)
    (hleft : r ≤ R.b ∨ ∃ v₀ ∈ Ico M.a r, 0 < resCDF κ v₀ ∧
      ∀ ε > 0, ∀ᶠ v in 𝓝[<] r, (z - ε) * (rateK M v * resCDF κ v) ≤ drive M κ lam v) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), 0 < (δ : ℝ) → (δ : ℝ) ≤ δ₀ →
      (z - ε) * δ ≤ P.u r := by
  intro ε hε
  have key := R.u_lower (r := r) (z := z - ε / 2) hra ?_ ?_ (ε / 2) (half_pos hε)
  · obtain ⟨δ₀, h0, h⟩ := key
    refine ⟨δ₀, h0, fun δ P h1 h2 => ?_⟩
    have := h δ P h1 h2
    have e : z - ε / 2 - ε / 2 = z - ε := by ring
    rwa [e] at this
  · obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hright (ε / 2) (half_pos hε))
    have hw' : r < w := hw
    refine ⟨min (w - r) (1 - r), lt_min (by linarith) (by linarith), resCDF κ r, hHr,
      by linarith [min_le_right (w - r) (1 - r)], fun v hv => ⟨hsub ⟨hv.1, ?_⟩,
        resCDF_mono κ hv.1.le⟩⟩
    linarith [hv.2, min_le_left (w - r) (1 - r)]
  · rcases hleft with h | ⟨v₀, hv₀, hH, h⟩
    · exact Or.inl fun δ P => P.S_eq_zero R.hbelow R.hlam (M.ha0.trans hra) h
    · right
      obtain ⟨w, hw, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h (ε / 2) (half_pos hε))
      have hw' : w < r := hw
      refine ⟨min (r - w) (r - v₀), lt_min (by linarith) (by linarith [hv₀.2]), resCDF κ v₀, hH,
        by linarith [min_le_right (r - w) (r - v₀), hv₀.1], fun v hv => ⟨hsub ⟨?_, hv.2⟩,
          resCDF_mono κ ?_⟩⟩
      · linarith [hv.1, min_le_left (r - w) (r - v₀)]
      · linarith [hv.1, min_le_right (r - w) (r - v₀)]

end Resp

/-! ### The drive of `SPA(r₀)` -/

/-- `(m-1) / (m (n-1))`. -/
noncomputable def kc (M : Market) : ℝ := ((M.m : ℝ) - 1) / (M.m * ((M.n : ℝ) - 1))

lemma kc_pos (M : Market) : 0 < kc M :=
  div_pos M.m_sub_one_pos_real (mul_pos M.m_pos_real M.n_sub_one_pos_real)

lemma rateK_mul_kc (M : Market) (v : ℝ) : rateK M v * (kc M * M.A v) = M.A v ^ (M.n - 1) := by
  have h1 := M.m_sub_one_pos_real.ne'
  have h2 := M.n_sub_one_pos_real.ne'
  have h3 := M.m_pos_real.ne'
  have e : M.n - 1 = M.n - 2 + 1 := by have := M.hn; omega
  unfold rateK kc
  rw [e, pow_succ]; field_simp

lemma drive_spa (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) {r₀ : ℝ} (h0 : 0 ≤ r₀)
    (h1 : r₀ ≤ 1) {v : ℝ} (hv : v ≤ 1) : drive M κ (det (SPA r₀ h0 h1)) v =
      M.A v ^ (M.n - 1) * ((if v < r₀ then 0 else 1) - resCDF κ v) := by
  unfold drive
  rw [lAlloc_det M _ (A_mono M) hv, alloc_SPA]
  split_ifs <;> ring

lemma ae_spa (r₀ : ℝ) (h0 : 0 ≤ r₀) (h1 : r₀ ≤ 1) (v : ℝ) :
    (det (SPA r₀ h0 h1) : Measure HierarchicalMech).real {mech | mech.r ≤ v} =
      if r₀ ≤ v then 1 else 0 := by
  have hm : MeasurableSet {mech : HierarchicalMech | mech.r ≤ v} :=
    measurableSet_le measurable_r measurable_const
  unfold det
  change (Measure.dirac (SPA r₀ h0 h1)).real {mech | mech.r ≤ v} = _
  rw [measureReal_def, Measure.dirac_apply' _ hm]
  by_cases h : r₀ ≤ v
  · rw [indicator_of_mem (by exact h), ite_eq_left h]; simp
  · rw [indicator_of_notMem (by exact h), ite_eq_right h]; simp

/-- Some reserve below `a` is drawn with positive probability. -/
def Low (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Prop :=
  ∃ v₀, 0 ≤ v₀ ∧ v₀ < M.a ∧ 0 < resCDF κ v₀

lemma resCDF_zero_of_not_low {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (h : ¬ Low M κ) {v : ℝ} (hv : v < M.a) : resCDF κ v = 0 := by
  rcases lt_or_ge v 0 with h0 | h0
  · exact resCDF_neg κ h0
  · exact le_antisymm (not_lt.mp fun hp => h ⟨v, h0, hv, hp⟩) (resCDF_nonneg κ v)

lemma Low.pos_a {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} (h : Low M κ) :
    0 < resCDF κ M.a := by
  obtain ⟨v, _, hva, hH⟩ := h
  exact hH.trans_le (resCDF_mono κ hva.le)

lemma Low.I_pos {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} (h : Low M κ) :
    0 < ∫ t in (0 : ℝ)..M.a, resCDF κ t := by
  obtain ⟨v, hv0, hva, hH⟩ := h
  exact integral_resCDF_pos κ hv0 hva hH

/-- Every direction dominated by `H`, or any direction in the low case, has a linear response, and
at every reserve above `a` either nobody sells below it or somebody does. -/
lemma exists_resp (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (lam : Lottery)
    (h : Low M κ ∨ ∃ C : ℝ, 1 ≤ C ∧
      ∀ v ≤ 1, (lam : Measure HierarchicalMech).real {mech | mech.r ≤ v} ≤ C * resCDF κ v) :
    ∃ R : Resp M κ lam, ∀ r, M.a ≤ r → (Low M κ → M.a < r) →
      r ≤ R.b ∨ ∃ v₀ ∈ Ico M.a r, 0 < resCDF κ v₀ := by
  by_cases hL : Low M κ
  · have ha := hL.pos_a
    obtain ⟨v, hv0, hva, hH⟩ := hL
    exact ⟨respOfLow M κ lam hv0 hva hH, fun r _ h' =>
      Or.inr ⟨M.a, ⟨le_rfl, h' ⟨v, hv0, hva, hH⟩⟩, ha⟩⟩
  · obtain ⟨C, hC, hdom⟩ := h.resolve_left hL
    obtain ⟨b, hb0, hb1, hbel, hab⟩ := exists_base κ
    refine ⟨respOfDominated M κ lam hC hdom hb0 hb1 hbel hab, fun r hr _ => ?_⟩
    by_cases hrb : r ≤ b
    · exact Or.inl hrb
    · push Not at hrb
      have hba : M.a ≤ b := by
        by_contra hcon
        push Not at hcon
        have h1 := hab ((b + M.a) / 2) (by linarith)
        rw [resCDF_zero_of_not_low hL (by linarith)] at h1
        exact lt_irrefl _ h1
      exact Or.inr ⟨(b + r) / 2, ⟨by linarith, by linarith⟩, hab _ (by linarith)⟩

lemma A_continuousAt (M : Market) {r : ℝ} (hr : r < 1) : ContinuousAt M.A r :=
  M.A_continuousOn_Iic.continuousAt (Iic_mem_nhds hr)

lemma rateK_continuousAt (M : Market) {r : ℝ} (hr : r < 1) : ContinuousAt (rateK M) r :=
  continuousAt_const.mul ((A_continuousAt M hr).pow _)

/-- Response to `SPA(r₀)` at a reserve `r ∈ [a, 1)`. -/
lemma spa_response (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) {r₀ : ℝ} (h0 : 0 ≤ r₀)
    (h1 : r₀ ≤ 1) (R : Resp M κ (det (SPA r₀ h0 h1))) {r : ℝ} (hra : M.a ≤ r) (hr1 : r < 1)
    (hHr : 0 < resCDF κ r)
    (hleft : r ≤ R.b ∨ ∃ v₀ ∈ Ico M.a r, 0 < resCDF κ v₀) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ (det (SPA r₀ h0 h1)) δ),
      0 < (δ : ℝ) → (δ : ℝ) ≤ δ₀ →
        (kc M * M.A r * ((if r₀ < r then 1 / resCDF κ r else 0) - 1) - ε) * δ ≤ P.u r := by
  have hA := A_continuousAt M hr1
  have hKc := rateK_continuousAt M hr1
  have hKr := rateK_pos M hr1.le
  have hid := rateK_mul_kc M r
  set z := kc M * M.A r * ((if r₀ < r then 1 / resCDF κ r else 0) - 1) with hz
  have hAr : 0 < M.A r ^ (M.n - 1) := pow_pos (M.A_pos hr1.le) _
  -- a limit version of the inequality on either side
  have side : ∀ (l : Filter ℝ) (Hl i : ℝ), l ≤ 𝓝 r → (∀ᶠ v in l, v ≤ 1) → 0 < Hl →
      Tendsto (resCDF κ) l (𝓝 Hl) → (∀ᶠ v in l, i ≤ (if v < r₀ then (0 : ℝ) else 1)) →
      (if r₀ < r then 1 / resCDF κ r else 0) * Hl ≤ i →
      ∀ ε > 0, ∀ᶠ v in l, (z - ε) * (rateK M v * resCDF κ v) ≤
        drive M κ (det (SPA r₀ h0 h1)) v := by
    intro l Hl i hl hle hHl hHt hi hzi ε hε
    have ht1 : Tendsto (fun v => M.A v ^ (M.n - 1) * (i - resCDF κ v) -
        (z - ε) * (rateK M v * resCDF κ v)) l
        (𝓝 (M.A r ^ (M.n - 1) * (i - Hl) - (z - ε) * (rateK M r * Hl))) :=
      (((hA.mono_left hl).pow _).mul (tendsto_const_nhds.sub hHt)).sub
        (((hKc.mono_left hl).mul hHt).const_mul _)
    have hpos : 0 < M.A r ^ (M.n - 1) * (i - Hl) - (z - ε) * (rateK M r * Hl) := by
      have e : M.A r ^ (M.n - 1) * (i - Hl) - (z - ε) * (rateK M r * Hl) =
          M.A r ^ (M.n - 1) * (i - (if r₀ < r then 1 / resCDF κ r else 0) * Hl) +
            ε * (rateK M r * Hl) := by
        rw [hz, ← hid]; ring
      rw [e]
      have h2 : 0 ≤ M.A r ^ (M.n - 1) * (i - (if r₀ < r then 1 / resCDF κ r else 0) * Hl) :=
        mul_nonneg hAr.le (sub_nonneg.mpr hzi)
      positivity
    filter_upwards [ht1.eventually (lt_mem_nhds hpos), hle, hi] with v hv hv1 hvi
    rw [drive_spa M κ h0 h1 hv1]
    have h3 : M.A v ^ (M.n - 1) * (i - resCDF κ v) ≤
        M.A v ^ (M.n - 1) * ((if v < r₀ then 0 else 1) - resCDF κ v) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (M.A_mem_Icc hv1).1 _)
    linarith
  have hle1 : ∀ᶠ v in 𝓝 r, v ≤ 1 := (gt_mem_nhds hr1).mono fun v hv => le_of_lt hv
  refine R.u_lower_lim (z := z) hra hr1 hHr ?_ ?_
  · refine side (𝓝[>] r) (resCDF κ r) (if r₀ < r then 1 else 0) nhdsWithin_le_nhds
      (hle1.filter_mono nhdsWithin_le_nhds) hHr (resCDF_rightCont κ r) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv' : r < v := hv
      split_ifs with h2 h3 <;> first | exact le_rfl | exact zero_le_one | (exfalso; linarith)
    · split_ifs with h2
      · rw [one_div, inv_mul_cancel₀ hHr.ne']
      · simp
  · rcases hleft with h | ⟨v₀, hv₀, hH⟩
    · exact Or.inl h
    · refine Or.inr ⟨v₀, hv₀, hH, ?_⟩
      have hmono := resCDF_mono κ
      refine side (𝓝[<] r) (Function.leftLim (resCDF κ) r) (if r₀ < r then 1 else 0)
        nhdsWithin_le_nhds (hle1.filter_mono nhdsWithin_le_nhds)
        (hH.trans_le (hmono.le_leftLim hv₀.2)) (hmono.tendsto_leftLim r) ?_ ?_
      · by_cases h2 : r₀ < r
        · filter_upwards [(lt_mem_nhds h2).filter_mono nhdsWithin_le_nhds] with v hv
          rw [ite_eq_left h2, ite_eq_right (not_lt.mpr (le_of_lt hv))]
        · refine Eventually.of_forall fun v => ?_
          rw [ite_eq_right h2]; split_ifs <;> norm_num
      · split_ifs with h2
        · rw [one_div, inv_mul_le_iff₀ hHr, mul_one]; exact hmono.leftLim_le le_rfl
        · simp

/-- Integral of the drive of `SPA(r₀)` against `v f - (1-F)/m`. -/
lemma integral_drive_spa (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) {r₀ : ℝ}
    (h0 : 0 ≤ r₀) (h1 : r₀ ≤ 1) :
    ∫ v in (0 : ℝ)..1, drive M κ (det (SPA r₀ h0 h1)) v * virt M v =
      (∫ v in r₀..1, M.A v ^ (M.n - 1) * virt M v) -
        ∫ v in (0 : ℝ)..1, resCDF κ v * (M.A v ^ (M.n - 1) * virt M v) := by
  have hsub : ∀ {x y : ℝ}, x ≤ 1 → y ≤ 1 → uIcc x y ⊆ Iic 1 := fun hx hy t ht =>
    ht.2.trans (max_le hx hy)
  have hψ : ∀ {x y : ℝ}, x ≤ 1 → y ≤ 1 →
      IntervalIntegrable (fun v => M.A v ^ (M.n - 1) * virt M v) volume x y := fun hx hy =>
    (virt_intervalIntegrable M hx hy).continuousOn_mul
      ((M.A_continuousOn_Iic.mono (hsub hx hy)).pow _)
  have hHψ := ii_bdd_mul (resCDF_intervalIntegrable κ 0 1)
    (fun v _ => by rw [abs_of_nonneg (resCDF_nonneg κ v)]; exact resCDF_le_one κ v)
    (hψ zero_le_one le_rfl)
  have hDi : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → IntervalIntegrable
      (fun v => drive M κ (det (SPA r₀ h0 h1)) v * virt M v +
        resCDF κ v * (M.A v ^ (M.n - 1) * virt M v)) volume x y := fun hx hy =>
    ((ii_bdd_mul (drive_intervalIntegrable M κ _ zero_le_one le_rfl)
      (fun v hv => Resp.abs_drive_le hv.2) (virt_intervalIntegrable M zero_le_one le_rfl)).add
      hHψ).mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
  have hD := ii_bdd_mul (drive_intervalIntegrable M κ (det (SPA r₀ h0 h1)) zero_le_one le_rfl)
    (fun v hv => Resp.abs_drive_le hv.2) (virt_intervalIntegrable M zero_le_one le_rfl)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [eq_sub_iff_add_eq, ← intervalIntegral.integral_add hD hHψ,
    ← intervalIntegral.integral_add_adjacent_intervals (hDi m0 ⟨h0, h1⟩) (hDi ⟨h0, h1⟩ m1)]
  have e1 : ∫ v in (0 : ℝ)..r₀, (drive M κ (det (SPA r₀ h0 h1)) v * virt M v +
      resCDF κ v * (M.A v ^ (M.n - 1) * virt M v)) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
    have hae : ∀ᵐ y : ℝ, y ≠ r₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [hae] with t ht hmem
    rw [uIoc_of_le h0] at hmem
    rw [drive_spa M κ h0 h1 (hmem.2.trans h1), ite_eq_left (lt_of_le_of_ne hmem.2 ht)]; ring
  rw [e1, zero_add]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le h1] at hv
  rw [drive_spa M κ h0 h1 hv.2, ite_eq_right (not_lt.mpr hv.1)]; ring

end CompetingLotteries

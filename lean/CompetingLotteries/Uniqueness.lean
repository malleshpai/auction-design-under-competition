import CompetingLotteries.Ode
import CompetingLotteries.Slack

/-!
# Theorem 1(ii), Theorem 1(iii) and Corollary 1

No assumption is made on `F` beyond those of `Market`.

* `theorem1_ii`: if `SPA(H)^m` is an equilibrium, then `ψ_m` is nondecreasing on `[v*, 1]` and at
  most zero on `[a, v*)`, and `SPA(H')^m` is an equilibrium if and only if `H'` is equivalent to
  `H*`, i.e. `H' = H*` on `[a, 1]` and `∫_0^a H' = ∫_0^a H*`.
* `theorem1_iii`: if moreover `ψ_m ≥ 0` on `[a, 1]`, then `H` is equivalent to the public reserve
  `ρ* < a`. Otherwise it is equivalent to no public reserve, and the highest reserve is `v* > a`.
* `corollary1`: `SPA(ρ)^m` is an equilibrium if and only if `ψ_m` is nonnegative and nondecreasing
  on `[a, 1]` and `ρ = ρ*`.
* `theorem4_uniqueness`: the characterization when `ψ_m` is nondecreasing, in which case an
  equilibrium exists.
* `theorem4_robust`, `theorem4_payoffs`: the continuations and payoffs of `SPA(H)^m` are those of
  `SPA(H*)^m`.
* `proposition2_ii`: if `a > 0` and `ψ_m(a) < 0`, then `SPA(ρ*)^m` is not an equilibrium.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}

/-! ### Preliminaries -/

lemma exists_top (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
    ∃ ζ : ℝ, ζ ≤ 1 ∧ resCDF κ ζ = 1 ∧ ∀ v < ζ, resCDF κ v < 1 := by
  set s : Set ℝ := {v | resCDF κ v = 1} with hs
  have h1 : (1 : ℝ) ∈ s := resCDF_one κ
  have hbd : BddBelow s := ⟨0, fun v hv => by
    by_contra h
    have hv' : resCDF κ v = 1 := hv
    rw [resCDF_neg κ (not_le.mp h)] at hv'
    exact zero_ne_one hv'⟩
  refine ⟨sInf s, csInf_le hbd h1, ?_, fun v hv => ?_⟩
  · refine tendsto_nhds_unique (resCDF_rightCont κ (sInf s)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨w, hw, hwv⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ hv
    have hw' : resCDF κ w = 1 := hw
    exact le_antisymm (hw' ▸ resCDF_mono κ hwv.le) (resCDF_le_one κ v)
  · exact lt_of_le_of_ne (resCDF_le_one κ v) fun h => notMem_of_lt_csInf hv hbd h

/-- Without an atom, `H` cannot jump up from zero. -/
lemma no_jump (hna : NoAtoms M κ) {y : ℝ} (hay : M.a < y) (hy1 : y < 1)
    (h : ∀ v < y, resCDF κ v = 0) : resCDF κ y = 0 := by
  have hc : ContinuousAt (resCDF κ) y := resCDF_continuousAt fun s hs =>
    hna.1 s (hs ▸ hay) (hs ▸ hy1)
  refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio y))) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (h v hv).symm

/-- A reserve of one is not an equilibrium. -/
lemma not_degenerate_one (heq : IsEquilibrium M (fun _ => randSPA κ)) :
    ¬ ∀ v < 1, resCDF κ v = 0 := by
  intro h
  have hae : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)),
      r = ⟨1, zero_le_one, le_rfl⟩ := by
    filter_upwards [ae_resCDF_pos κ] with r hr
    refine Subtype.ext (le_antisymm r.2.2 ?_)
    by_contra hcon
    rw [h r (not_le.mp hcon)] at hr
    exact lt_irrefl _ hr
  have hκ : κ = ⟨Measure.dirac ⟨1, zero_le_one, le_rfl⟩, inferInstance⟩ := by
    apply Subtype.ext
    change (κ : Measure (Icc (0 : ℝ) 1)) = Measure.dirac _
    have h1 : Measure.map (fun r : Icc (0 : ℝ) 1 => r) (κ : Measure (Icc (0 : ℝ) 1)) =
        Measure.map (fun _ => (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))
          (κ : Measure (Icc (0 : ℝ) 1)) := Measure.map_congr hae
    rw [Measure.map_id', Measure.map_const, measure_univ, one_smul] at h1
    exact h1
  rw [hκ] at heq
  simp_rw [randSPA_dirac 1 zero_le_one le_rfl] at heq
  exact theorem2_not_equilibrium M 1 M.ha1.le le_rfl heq

/-- If all reserves are at most `a`, then marginal revenue at `a` is nonnegative. This does not
use that `ψ_m` is monotone. -/
lemma psi_a_nonneg (heq : IsEquilibrium M (fun _ => randSPA κ)) (h1 : resCDF κ M.a = 1) :
    0 ≤ M.psi M.a := by
  have hna := noAtoms heq
  have hc := contact_a heq hna (by rw [h1]; exact one_pos)
  refine psi_nonneg_of_max le_rfl M.ha1 fun r hr => ?_
  have hHr : resCDF κ r = 1 := le_antisymm (resCDF_le_one κ r) (h1 ▸ resCDF_mono κ hr.1)
  have h2 := spa_high heq hr.1 hr.2 (by rw [hHr]; exact one_pos)
  rw [← hc] at h2
  unfold WW at h2
  rw [TT_eq_zero h1 hr.1, TT_eq_zero h1 le_rfl] at h2
  linarith

/-! ### Necessary conditions, and `H = H*` on `[a, 1]` -/

/-- Monotonicity of `ψ_m` extends to the end points of an interval. -/
lemma psi_monotoneOn_Icc {x y : ℝ} (hx : M.a ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (h : MonotoneOn M.psi (Ioo x y)) : MonotoneOn M.psi (Icc x y) :=
  monotoneOn_Icc_of_Ioo hxy ((psi_continuousOn M).mono (Icc_subset_Icc hx hy)) h

/-- Above the highest reserve, `ψ_m` is nondecreasing. -/
lemma psi_mono_above (heq : IsEquilibrium M (fun _ => randSPA κ)) {ζ : ℝ} (haζ : M.a ≤ ζ)
    (hζ1 : ζ < 1) (hζ : resCDF κ ζ = 1) : MonotoneOn M.psi (Icc ζ 1) :=
  psi_monotoneOn_Icc haζ hζ1 le_rfl (ironing heq haζ le_rfl one_pos fun v hv =>
    le_antisymm (resCDF_le_one κ v) (hζ ▸ resCDF_mono κ hv.1.le))

/-- Where the reserve is drawn, marginal revenue is at most zero, and `H' = H · HStarRate`. -/
lemma active (heq : IsEquilibrium M (fun _ => randSPA κ)) {l ζ : ℝ} (hal : M.a ≤ l) (hζ1 : ζ ≤ 1)
    (h : ∀ v ∈ Ioo l ζ, 0 < resCDF κ v ∧ resCDF κ v < 1) {x : ℝ} (hx : x ∈ Ioo l ζ) :
    HasDerivAt (resCDF κ) (resCDF κ x * HStarRate M x) x ∧ 0 ≤ HStarRate M x ∧ M.psi x ≤ 0 := by
  have hna := noAtoms heq
  have hd : HasDerivAt (resCDF κ) (resCDF κ x * HStarRate M x) x :=
    H_hasDerivAt hna hal hζ1 (fun v hv' => ⟨(h v hv').1,
      contact heq hna (hal.trans hv'.1.le) (h v hv').1 (h v hv').2⟩) hx
  have h1 : 0 ≤ resCDF κ x * HStarRate M x := by
    rw [← hd.deriv]; exact (resCDF_mono κ).deriv_nonneg
  have h2 : 0 ≤ HStarRate M x := nonneg_of_mul_nonneg_right h1 (h x hx).1
  refine ⟨hd, h2, ?_⟩
  have hx' : x ∈ Icc M.a 1 := ⟨hal.trans hx.1.le, hx.2.le.trans hζ1⟩
  rw [HStarRate_above_a M hx'] at h2
  by_contra hpos
  push Not at hpos
  have hx0 : 0 < x := (M.ha0.trans hal).trans_lt hx.1
  have : 0 < ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) * (M.f x * M.psi x / (x * M.A x)) :=
    mul_pos (div_pos M.n_sub_one_pos_real M.m_sub_one_pos_real)
      (div_pos (mul_pos (M.hf_pos x hx') hpos) (mul_pos hx0 (M.A_pos hx'.2)))
  linarith

/-- The highest reserve is `v*`, and `ψ_m` is nondecreasing above it. -/
lemma top_eq (heq : IsEquilibrium M (fun _ => randSPA κ)) {l ζ : ℝ} (hal : M.a ≤ l) (hlζ : l < ζ)
    (hζ1 : ζ ≤ 1) (hζ : resCDF κ ζ = 1)
    (h : ∀ v ∈ Ioo l ζ, 0 < resCDF κ v ∧ resCDF κ v < 1) :
    ζ = rrVStar M ∧ MonotoneOn M.psi (Icc (rrVStar M) 1) := by
  have hna := noAtoms heq
  have hl0 : 0 ≤ l := M.ha0.trans hal
  have haζ : M.a ≤ ζ := hal.trans hlζ.le
  have hcontAt : ∀ y, M.a < y → y < 1 → ContinuousAt (resCDF κ) y := fun y h1 h2 =>
    resCDF_continuousAt fun s hs => hna.1 s (hs ▸ h1) (hs ▸ h2)
  -- marginal revenue is one at the top, so the highest reserve is below one
  have hζ1' : ζ < 1 := by
    refine lt_of_le_of_ne hζ1 fun h1 => ?_
    have hsub : Ioo l ζ ⊆ Icc M.a 1 := fun x hx => ⟨hal.trans hx.1.le, hx.2.le.trans hζ1⟩
    have ht : Tendsto M.psi (𝓝[Ioo l ζ] ζ) (𝓝 (M.psi ζ)) :=
      (psi_continuousOn M ζ ⟨haζ, hζ1⟩).mono_left (nhdsWithin_mono _ hsub)
    have hne : (𝓝[Ioo l ζ] ζ).NeBot := right_nhdsWithin_Ioo_neBot hlζ
    have h0 : M.psi ζ ≤ 0 := le_of_tendsto ht
      (eventually_nhdsWithin_of_forall fun x hx => (active heq hal hζ1 h hx).2.2)
    rw [h1, psi_one] at h0
    linarith
  have hmono := psi_mono_above heq haζ hζ1' hζ
  -- the condition for a reserve just above the highest one
  have hψζ : 0 ≤ M.psi ζ := by
    obtain ⟨w, hw⟩ := exists_between hlζ
    have hWζ : WW M κ ζ = C0 M κ := by
      have hcont := WW_continuousOn (M := M) (hl0.trans hw.1.le) (h w hw).1
        fun y h1 h2 => hna.1 y ((hal.trans_lt hw.1).trans h1) h2
      have hsub : Ioo w ζ ⊆ Icc w 1 := fun x hx => ⟨hx.1.le, hx.2.le.trans hζ1⟩
      have hne : (𝓝[Ioo w ζ] ζ).NeBot := right_nhdsWithin_Ioo_neBot hw.2
      exact tendsto_nhds_unique ((hcont ζ ⟨hw.2.le, hζ1⟩).mono_left (nhdsWithin_mono _ hsub))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
          (contact heq hna (hal.trans (hw.1.trans hx.1).le) (h x ⟨hw.1.trans hx.1, hx.2⟩).1
            (h x ⟨hw.1.trans hx.1, hx.2⟩).2).symm))
    refine psi_nonneg_of_max haζ hζ1' fun r hr => ?_
    have hHr : resCDF κ r = 1 := le_antisymm (resCDF_le_one κ r) (hζ ▸ resCDF_mono κ hr.1)
    have h2 := spa_high heq (haζ.trans hr.1) hr.2 (by rw [hHr]; exact one_pos)
    rw [← hWζ] at h2
    unfold WW at h2
    rw [TT_eq_zero hζ hr.1, TT_eq_zero hζ le_rfl] at h2
    linarith
  have hle : rrVStar M ≤ ζ := rrVStar_le M ⟨haζ, hζ1⟩ fun w hw =>
    hψζ.trans (hmono ⟨le_rfl, hζ1⟩ hw hw.1)
  suffices hge : ζ ≤ rrVStar M by
    have he := le_antisymm hge hle
    exact ⟨he, he ▸ hmono⟩
  by_contra hcon
  push Not at hcon
  -- otherwise `ψ_m` vanishes just below `ζ`, and `H` would have to jump
  set c := max (rrVStar M) l with hc
  have hcζ : c < ζ := max_lt hcon hlζ
  have hpsi0 : ∀ x ∈ Ioo c ζ, M.psi x = 0 := fun x hx =>
    le_antisymm (active heq hal hζ1 h ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩).2.2
      (psi_nonneg_above M ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans hζ1⟩)
  obtain ⟨w, hw⟩ := exists_between hcζ
  have hwl : l < w := (le_max_right _ _).trans_lt hw.1
  have hconst := constant_of_has_deriv_right_zero (f := resCDF κ) (a := w) (b := ζ)
    (fun y hy => (hcontAt y (hal.trans_lt (hwl.trans_le hy.1))
      (hy.2.trans_lt hζ1')).continuousWithinAt)
    (fun x hx => by
      have hx' : x ∈ Ioo l ζ := ⟨hwl.trans_le hx.1, hx.2⟩
      have h2 := (active heq hal hζ1 h hx').1
      rw [HStarRate_above_a M ⟨hal.trans hx'.1.le, hx.2.le.trans hζ1⟩,
        hpsi0 x ⟨hw.1.trans_le hx.1, hx.2⟩, mul_zero, zero_div, mul_zero, mul_zero] at h2
      exact h2.hasDerivWithinAt) ζ ⟨hw.2.le, le_rfl⟩
  have := (h w ⟨hwl, hw.2⟩).2
  rw [← hconst, hζ] at this
  exact lt_irrefl _ this

/-- **Theorem 1(ii), necessary conditions and uniqueness on `[a, 1]`.** -/
theorem necessity (heq : IsEquilibrium M (fun _ => randSPA κ)) :
    MonotoneOn M.psi (Icc (rrVStar M) 1) ∧ (∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0) ∧
      ∀ v ∈ Icc M.a 1, resCDF κ v = HStar M v := by
  have hna := noAtoms heq
  by_cases h1 : resCDF κ M.a = 1
  · have hmono := psi_mono_above heq le_rfl M.ha1 h1
    have hv := rrVStar_eq_a_of_psi_nonneg M (psi_nonneg_of_monotone M hmono (psi_a_nonneg heq h1))
    refine ⟨hv.symm ▸ hmono, fun v hv' => absurd (hv ▸ hv'.2) (not_lt.mpr hv'.1), fun v hv' => ?_⟩
    rw [HStar_of_rrVStar_le M (hv.le.trans hv'.1)]
    exact le_antisymm (resCDF_le_one κ v) (h1 ▸ resCDF_mono κ hv'.1)
  obtain ⟨ζ, hζ1, hζ, hζlt⟩ := exists_top κ
  obtain ⟨b, hb0, hb1, hbz, hbpos⟩ := exists_base κ
  have haζ : M.a < ζ := by
    by_contra h
    exact h1 (le_antisymm (resCDF_le_one κ _) (hζ ▸ resCDF_mono κ (not_lt.mp h)))
  have hbζ : b < ζ := by
    rcases lt_trichotomy b ζ with h | h | h
    · exact h
    · exfalso
      rcases hζ1.eq_or_lt with h2 | h2
      · exact not_degenerate_one heq (by rw [← h2, ← h]; exact hbz)
      · have := no_jump hna haζ h2 (h ▸ hbz)
        rw [hζ] at this; exact one_ne_zero this
    · rw [hbz ζ h] at hζ; exact absurd hζ zero_ne_one
  set l := max M.a b with hl
  have hal : M.a ≤ l := le_max_left _ _
  have hlζ : l < ζ := max_lt haζ hbζ
  have hl0 : 0 ≤ l := M.ha0.trans hal
  have h01 : ∀ v ∈ Ioo l ζ, 0 < resCDF κ v ∧ resCDF κ v < 1 := fun v hv =>
    ⟨hbpos v ((le_max_right _ _).trans_lt hv.1), hζlt v hv.2⟩
  obtain ⟨hζv, hP1⟩ := top_eq heq hal hlζ hζ1 hζ h01
  have hact := fun x (hx : x ∈ Ioo l ζ) => active heq hal hζ1 h01 hx
  have hζ1' : ζ < 1 := hζv ▸ rrVStar_lt_one M
  have hcontAt : ∀ y, M.a < y → y < 1 → ContinuousAt (resCDF κ) y := fun y h2 h3 =>
    resCDF_continuousAt fun s hs => hna.1 s (hs ▸ h2) (hs ▸ h3)
  -- the ratio `H / H*` is constant
  have hgt : ∀ v, l < v → resCDF κ v = HStar M v := by
    intro v hv
    rcases le_or_gt ζ v with h | h
    · rw [HStar_of_rrVStar_le M (hζv ▸ h)]
      exact le_antisymm (resCDF_le_one κ v) (hζ ▸ resCDF_mono κ h)
    have hpos : ∀ x, v ≤ x → 0 < HStar M x := fun x hx => HStar_pos M (hl0.trans_lt (hv.trans_le hx))
    have hconst := constant_of_has_deriv_right_zero (f := fun x => resCDF κ x / HStar M x)
      (a := v) (b := ζ)
      (fun y hy => ((hcontAt y (hal.trans_lt (hv.trans_le hy.1)) (hy.2.trans_lt hζ1')).div
        (HStar_continuous M).continuousAt (hpos y hy.1).ne').continuousWithinAt)
      (fun x hx => by
        have hxl : l < x := hv.trans_le hx.1
        have h2 := (hact x ⟨hxl, hx.2⟩).1.div
          (HStar_hasDerivAt_above_a M (hal.trans_lt hxl) (hζv ▸ hx.2)) (hpos x hx.1).ne'
        rw [show HRate M x = HStarRate M x from max_eq_left (hact x ⟨hxl, hx.2⟩).2.1] at h2
        have e : (resCDF κ x * HStarRate M x * HStar M x -
            resCDF κ x * (HStar M x * HStarRate M x)) / HStar M x ^ 2 = 0 := by
          rw [show resCDF κ x * HStarRate M x * HStar M x -
            resCDF κ x * (HStar M x * HStarRate M x) = 0 by ring, zero_div]
        rw [e] at h2
        exact h2.hasDerivWithinAt) ζ ⟨h.le, le_rfl⟩
    rw [hζ, hζv, HStar_rrVStar, div_one] at hconst
    exact ((eq_div_iff (hpos v le_rfl).ne').mp hconst).symm.trans (one_mul _)
  have hat : resCDF κ l = HStar M l := by
    refine tendsto_nhds_unique (resCDF_rightCont κ l) ?_
    refine ((HStar_continuous M).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (hgt v hv).symm
  have hba : b ≤ M.a := by
    by_contra h
    push Not at h
    have hlb : l = b := max_eq_right h.le
    have h2 := no_jump hna h (hbζ.trans hζ1') hbz
    rw [hlb, h2] at hat
    exact absurd hat (HStar_pos M (M.ha0.trans_lt h)).ne
  have hla : l = M.a := max_eq_left hba
  have hneg : ∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0 := by
    intro v hv
    rcases hv.1.eq_or_lt with h | h
    · have hav : M.a < rrVStar M := hv.1.trans_lt hv.2
      have hsub : Ioo M.a (rrVStar M) ⊆ Icc M.a 1 := fun x hx =>
        ⟨hx.1.le, hx.2.le.trans (rrVStar_mem_Icc M).2⟩
      have hne : (𝓝[Ioo M.a (rrVStar M)] M.a).NeBot := left_nhdsWithin_Ioo_neBot hav
      rw [← h]
      exact le_of_tendsto ((psi_continuousOn M M.a ⟨le_rfl, M.ha1.le⟩).mono_left
        (nhdsWithin_mono _ hsub)) (eventually_nhdsWithin_of_forall fun x hx =>
          (hact x ⟨hla.trans_lt hx.1, hζv ▸ hx.2⟩).2.2)
    · exact (hact v ⟨hla.trans_lt h, hζv ▸ hv.2⟩).2.2
  refine ⟨hP1, hneg, fun v hv => ?_⟩
  rcases hv.1.eq_or_lt with h | h
  · rw [← h, ← hla]; exact hat
  · exact hgt v (hla ▸ h)

/-! ### The mean -/

lemma EA_eq : EA M κ = M.a * resCDF κ M.a - I0 M κ := by
  obtain ⟨hi, h⟩ := avg_pos_part (M := M) (κ := κ)
  have e : ∀ r : Icc (0 : ℝ) 1, (if (r : ℝ) ≤ M.a then (r : ℝ) else 0) =
      ({r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ M.a}).indicator (fun _ => M.a) r - max (M.a - r) 0 := by
    intro r
    simp only [indicator, mem_ofPred_eq]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  unfold EA
  simp_rw [e]
  rw [integral_sub ((integrable_const _).indicator (measurableSet_res_le M.a)) hi, h,
    integral_indicator_const _ (measurableSet_res_le M.a), smul_eq_mul, mul_comm]
  rfl

/-- In equilibrium, `∫_0^a H` is a fixed multiple of `H(a)`. -/
lemma I0_formula (heq : IsEquilibrium M (fun _ => randSPA κ)) (hL : Low M κ) :
    I0 M κ * (1 + kc M * M.A M.a * (M.m : ℝ) ^ 2) =
      kc M * M.A M.a * (M.m : ℝ) ^ 2 * (M.a * resCDF κ M.a) := by
  have hB := (low_equalities heq (noAtoms heq) hL).2
  have hI : 0 < I0 M κ := hL.I_pos
  have hm := M.m_pos_real
  unfold BB at hB
  have h1 := (mul_eq_zero.mp hB).resolve_left (pow_pos (M.A_pos M.ha1.le) _).ne'
  rw [EA_eq] at h1
  field_simp at h1
  linarith

lemma low_of_eq (hna : NoAtoms M κ) (ha : 0 < M.a) (h : resCDF κ M.a = HStar M M.a) :
    Low M κ := by
  rcases hna.2 with hL | h0 | hat
  · exact hL
  · exact absurd h0 ha.ne'
  · by_contra hL
    have hc : ContinuousAt (resCDF κ) M.a := resCDF_continuousAt hat
    have h0 : resCDF κ M.a = 0 := by
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio M.a))) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (resCDF_zero_of_not_low hL hv).symm
    rw [h] at h0
    exact absurd h0 (HStar_pos M ha).ne'

/-- `a H*(a)` is a fixed multiple of `∫_0^a H*`, since `H*` is a power function below `a`. -/
lemma mul_HStar_a (M : Market) : M.a * HStar M M.a =
    (1 + ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2) * ∫ v in (0 : ℝ)..M.a, HStar M v := by
  rw [mul_HStar_sub M ⟨M.ha0, M.ha1.le⟩, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le M.ha0, intervalIntegral.integral_of_le M.ha0,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv0 : 0 < v := hv.1
  simp only [hStar]
  rw [ite_eq_left ⟨hv.1, hv.2.trans_le (rrVStar_mem_Icc M).1⟩, HRate_below_a M hv.1 hv.2]
  field_simp

/-- **Theorem 1(ii), uniqueness below `a`.** -/
theorem integral_resCDF_eq_HStar (heq : IsEquilibrium M (fun _ => randSPA κ)) :
    ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, HStar M v := by
  rcases M.ha0.eq_or_lt with h0 | ha
  · rw [← h0, intervalIntegral.integral_same, intervalIntegral.integral_same]
  have hHa := (necessity heq).2.2 M.a ⟨le_rfl, M.ha1.le⟩
  have h1 := I0_formula heq (low_of_eq (noAtoms heq) ha hHa)
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn1 := M.n_sub_one_pos_real
  have hK : kc M * M.A M.a * (M.m : ℝ) ^ 2 = ((M.m : ℝ) - 1) ^ 2 / ((M.n : ℝ) - 1) := by
    unfold kc Market.A; rw [M.hF_a]; field_simp; ring
  rw [hK, hHa, mul_HStar_a M] at h1
  change I0 M κ = _
  field_simp at h1
  have h2 : 0 < (M.n : ℝ) - 1 + ((M.m : ℝ) - 1) ^ 2 := by positivity
  refine mul_right_cancel₀ h2.ne' ?_
  linarith

/-! ### Sufficiency -/

lemma rr_intervalIntegrable (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (θ : VisitStrategy M)
    (j : Fin M.m) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable (rrAlloc M (resCDF κ) (effDist M θ j)) volume x y := by
  have hs : uIcc x y ⊆ Iic (1 : ℝ) := fun _ ht => ht.2.trans (max_le hx hy)
  have hm := vs_effDist_monotoneOn θ j
  have h0 : ∀ t ∈ Iic (1 : ℝ), 0 ≤ effDist M θ j t := fun _ ht => effDist_nonneg θ j ht
  refine MonotoneOn.intervalIntegrable fun s hs' t ht hst => ?_
  exact mul_le_mul (resCDF_mono κ hst) (pow_le_pow_left₀ (h0 s (hs hs')) (hm (hs hs') (hs ht) hst) _)
    (pow_nonneg (h0 s (hs hs')) _) (resCDF_nonneg κ t)

/-- Only `H` on `[a, 1]` and `∫_0^a H` matter for buyers with values in `[a, 1]`. -/
lemma lSurplus_congr {κ κ' : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (h : ∀ v ∈ Icc M.a 1, resCDF κ v = resCDF κ' v)
    (hI : ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, resCDF κ' v)
    (θ : VisitStrategy M) (j : Fin M.m) {v : ℝ} (hv : v ∈ Icc M.a 1) :
    lSurplus M (randSPA κ) (effDist M θ j) v = lSurplus M (randSPA κ') (effDist M θ j) v := by
  have ha1 := M.ha1.le
  rw [lSurplus_randSPA M κ (vs_effDist_monotoneOn θ j) hv.2,
    lSurplus_randSPA M κ' (vs_effDist_monotoneOn θ j) hv.2]
  unfold rrSurplus
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (rr_intervalIntegrable κ θ j zero_le_one ha1) (rr_intervalIntegrable κ θ j ha1 hv.2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (rr_intervalIntegrable κ' θ j zero_le_one ha1)
      (rr_intervalIntegrable κ' θ j ha1 hv.2)]
  have e : ∀ κ₀ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      ∫ u in (0 : ℝ)..M.a, rrAlloc M (resCDF κ₀) (effDist M θ j) u =
        (∫ u in (0 : ℝ)..M.a, resCDF κ₀ u) * effDist M θ j M.a ^ (M.n - 1) := fun κ₀ => by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le M.ha0] at hu
    simp only [rrAlloc]
    rw [effDist_eq_at_a M θ j hu.2]
  rw [e κ, e κ', hI]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hv.1] at hu
  simp only [rrAlloc]
  rw [h u ⟨hu.1, hu.2.trans hv.2⟩]

lemma lSellerRev_congr {κ κ' : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (h : ∀ v ∈ Icc M.a 1, resCDF κ v = resCDF κ' v)
    (hI : ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, resCDF κ' v)
    (θ : VisitStrategy M) (j : Fin M.m) :
    lSellerRev M (randSPA κ) θ j = lSellerRev M (randSPA κ') θ j := by
  unfold lSellerRev
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le M.ha1.le] at hv
  simp only [lPayment]
  rw [lSurplus_congr h hI θ j hv, lAlloc_randSPA M κ (vs_effDist_monotoneOn θ j) hv.2,
    lAlloc_randSPA M κ' (vs_effDist_monotoneOn θ j) hv.2]
  simp only [rrAlloc]
  rw [h v hv]

/-- **Lemma A.1 for `H*`.** If `H = H*` on `[a, 1]` and `∫_0^a H = ∫_0^a H*`, then `SPA(H)^m` has
the same continuations as `SPA(H*)^m`, and in each of them every buyer with a value in `[a, 1]`
and every seller has the same payoff. -/
theorem theorem4_payoffs (h : ∀ v ∈ Icc M.a 1, resCDF κ v = HStar M v)
    (hI : ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, HStar M v)
    (θ : VisitStrategy M) :
    (IsSRL M (fun _ => randSPA κ) θ ↔ IsSRL M (hStarProfile M) θ) ∧
    ∀ j : Fin M.m,
      (∀ v ∈ Icc M.a 1, lSurplus M (randSPA κ) (effDist M θ j) v =
        lSurplus M (spaHStar M) (effDist M θ j) v) ∧
      lSellerRev M (randSPA κ) θ j = lSellerRev M (spaHStar M) θ j := by
  have h' : ∀ v ∈ Icc M.a 1, resCDF κ v = resCDF (kStar M) v := fun v hv => by
    rw [h v hv, resCDF_kStar]
  have hI' : ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, resCDF (kStar M) v := by
    rw [hI, funext (resCDF_kStar M)]
  exact ⟨isSRL_congr_surplus M fun j v hv => lSurplus_congr h' hI' θ j hv, fun j =>
    ⟨fun v hv => lSurplus_congr h' hI' θ j hv, lSellerRev_congr h' hI' θ j⟩⟩

/-- Two distributions of the reserve are equivalent if they agree on `[a, 1]` and have the same
integral over `[0, a]`. -/
def EquivRes (M : Market) (κ κ' : ProbabilityMeasure (Icc (0 : ℝ) 1)) : Prop :=
  (∀ v ∈ Icc M.a 1, resCDF κ v = resCDF κ' v) ∧
    ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, resCDF κ' v

lemma EquivRes.symm {κ κ' : ProbabilityMeasure (Icc (0 : ℝ) 1)} (h : EquivRes M κ κ') :
    EquivRes M κ' κ := ⟨fun v hv => (h.1 v hv).symm, h.2.symm⟩

lemma EquivRes.trans {κ κ' κ'' : ProbabilityMeasure (Icc (0 : ℝ) 1)} (h : EquivRes M κ κ')
    (h' : EquivRes M κ' κ'') : EquivRes M κ κ'' :=
  ⟨fun v hv => (h.1 v hv).trans (h'.1 v hv), h.2.trans h'.2⟩

lemma equivRes_kStar_iff : EquivRes M κ (kStar M) ↔
    (∀ v ∈ Icc M.a 1, resCDF κ v = HStar M v) ∧
      ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, HStar M v := by
  unfold EquivRes
  rw [funext (resCDF_kStar M)]

/-- **Lemma A.1.** An equilibrium in which every seller draws the reserve from `H` stays one if `H`
is replaced by an equivalent distribution. -/
theorem EquivRes.isEquilibrium {κ κ' : ProbabilityMeasure (Icc (0 : ℝ) 1)} (h : EquivRes M κ κ')
    (heq : IsEquilibrium M (fun _ => randSPA κ)) : IsEquilibrium M (fun _ => randSPA κ') := by
  classical
  obtain ⟨σ, hσ⟩ := heq
  -- read `SPA(H')` as `SPA(H)`
  let T : Lottery → Lottery := fun ν => if ν = randSPA κ' then randSPA κ else ν
  have hT : T (randSPA κ') = randSPA κ := ite_eq_left rfl
  have hS : ∀ (ν : Lottery) (θ : VisitStrategy M) (j : Fin M.m), ∀ v ∈ Icc M.a 1,
      lSurplus M (T ν) (effDist M θ j) v = lSurplus M ν (effDist M θ j) v := by
    intro ν θ j v hv
    by_cases hν : ν = randSPA κ'
    · rw [hν, hT]; exact lSurplus_congr h.1 h.2 θ j hv
    · simp only [T]; rw [ite_eq_right hν]
  have hR : ∀ (ν : Lottery) (θ : VisitStrategy M) (j : Fin M.m),
      lSellerRev M (T ν) θ j = lSellerRev M ν θ j := by
    intro ν θ j
    by_cases hν : ν = randSPA κ'
    · rw [hν, hT]; exact lSellerRev_congr h.1 h.2 θ j
    · simp only [T]; rw [ite_eq_right hν]
  let σ' : ContinuationRule M :=
    { visit := fun μs => σ.visit (fun j => T (μs j))
      sr := fun μs => (isSRL_congr_surplus M fun j v hv => hS (μs j) _ j v hv).mp (σ.sr _) }
  refine ⟨σ', fun j ν => ?_⟩
  have h1 := hσ j (T ν)
  have e1 : (fun k => T (Function.update (fun _ : Fin M.m => randSPA κ') j ν k)) =
      Function.update (fun _ => randSPA κ) j (T ν) := by
    funext k
    by_cases hk : k = j
    · subst hk; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk, hT]
  unfold ContinuationRule.payoff at h1 ⊢
  rw [Function.update_self] at h1 ⊢
  simp only [σ']
  rw [e1, hT, ← hR ν, ← lSellerRev_congr h.1 h.2]
  exact h1

/-- Under (P1)–(P3), `SPA(H)^m` is a robust equilibrium for every `H` equivalent to `H*`. -/
theorem theorem4_robust (hW : Weak M)
    (h : ∀ v ∈ Icc M.a 1, resCDF κ v = HStar M v)
    (hI : ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, HStar M v) :
    IsRobustEquilibrium M (fun _ => randSPA κ) := by
  refine robust_of_seller0 fun ν θ θ' hθ hθ' => ?_
  have h1 : IsSRL M (Function.update (hStarProfile M) 0 ν) θ := by
    refine (isSRL_congr_surplus M fun j v hv => ?_).mp hθ
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact ((theorem4_payoffs h hI θ).2 j).1 v hv
  have h2 := (theorem4_payoffs h hI θ').1.mp hθ'
  exact (hStar_deviation_bound M hW ν h1 h2).trans_eq ((theorem4_payoffs h hI θ').2 0).2.symm

/-- **Theorem 1(ii).** Suppose that `SPA(H)^m` is an equilibrium. Then `ψ_m` is nondecreasing on
`[v*, 1]` and at most zero on `[a, v*)`. Further, `SPA(H')^m` is an equilibrium if and only if `H'`
is equivalent to `H*`, i.e. `H' = H*` on `[a, 1]` and `∫_0^a H' = ∫_0^a H*`. -/
theorem theorem1_ii (M : Market) {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (heq : IsEquilibrium M (fun _ => randSPA κ)) :
    MonotoneOn M.psi (Icc (rrVStar M) 1) ∧ (∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0) ∧
      ∀ κ' : ProbabilityMeasure (Icc (0 : ℝ) 1), IsEquilibrium M (fun _ => randSPA κ') ↔
        (∀ v ∈ Icc M.a 1, resCDF κ' v = HStar M v) ∧
          ∫ v in (0 : ℝ)..M.a, resCDF κ' v = ∫ v in (0 : ℝ)..M.a, HStar M v := by
  have key : ∀ {κ₀ : ProbabilityMeasure (Icc (0 : ℝ) 1)}, IsEquilibrium M (fun _ => randSPA κ₀) →
      EquivRes M κ₀ (kStar M) := fun h =>
    equivRes_kStar_iff.mpr ⟨(necessity h).2.2, integral_resCDF_eq_HStar h⟩
  refine ⟨(necessity heq).1, (necessity heq).2.1, fun κ' => ⟨fun h =>
    equivRes_kStar_iff.mp (key h), fun h => ?_⟩⟩
  exact ((key heq).trans (equivRes_kStar_iff.mpr h).symm).isEquilibrium heq

/-- **Theorem 1(ii), last claim, when `ψ_m` is nondecreasing.** If `ψ_m` is nondecreasing on
`[a, 1]`, then `SPA(H)^m` is an equilibrium if and only if `H = H*` on `[a, 1]` and
`∫_0^a H = ∫_0^a H*`. -/
theorem theorem4_uniqueness (M : Market) (hpsi : MonotoneOn M.psi (Icc M.a 1))
    (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
    IsEquilibrium M (fun _ => randSPA κ) ↔
      (∀ v ∈ Icc M.a 1, resCDF κ v = HStar M v) ∧
      ∫ v in (0 : ℝ)..M.a, resCDF κ v = ∫ v in (0 : ℝ)..M.a, HStar M v :=
  ⟨fun h => ((theorem1_ii M h).2.2 κ).mp h,
    fun h => (theorem4_robust (weak_of_monotone M hpsi) h.1 h.2).isEquilibrium⟩

/-! ### Deterministic reserves -/

/-- A deterministic reserve as a distribution. -/
noncomputable def diracRes (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ProbabilityMeasure (Icc (0 : ℝ) 1) := ⟨Measure.dirac ⟨ρ, hρ0, hρ1⟩, inferInstance⟩

lemma resCDF_diracRes {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (v : ℝ) :
    resCDF (diracRes ρ hρ0 hρ1) v = if ρ ≤ v then 1 else 0 := by
  unfold resCDF diracRes
  rw [ProbabilityMeasure.coe_mk, measureReal_def, Measure.dirac_apply' _ (measurableSet_res_le v)]
  simp only [indicator, mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> simp

lemma spaProfile_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    spaProfile M ρ hρ0 hρ1 = fun _ => randSPA (diracRes ρ hρ0 hρ1) := by
  funext _
  exact (randSPA_dirac ρ hρ0 hρ1).symm

/-- **Lemma B.5(ii).** If `a > 0` and `ψ_m(a) < 0`, then `SPA(ρ*)^m` is not an equilibrium. -/
theorem proposition2_ii (M : Market) (ha : 0 < M.a) (hneg : M.psi M.a < 0) :
    ¬ IsEquilibrium M (spaProfile M M.rhoStar M.rhoStar_nonneg
      ((M.rhoStar_lt_a ha).le.trans M.ha1.le)) := by
  intro h
  rw [spaProfile_eq] at h
  have := psi_a_nonneg h (by rw [resCDF_diracRes, ite_eq_left (M.rhoStar_lt_a ha).le])
  linarith

lemma integral_resCDF_diracRes {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρa : ρ ≤ M.a) :
    ∫ v in (0 : ℝ)..M.a, resCDF (diracRes ρ hρ0 hρ1) v = M.a - ρ := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (resCDF (diracRes ρ hρ0 hρ1)) volume x y := fun x y =>
    (resCDF_mono _).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ρ) (hi ρ M.a)]
  have h1 : ∫ v in (0 : ℝ)..ρ, resCDF (diracRes ρ hρ0 hρ1) v = 0 := by
    rw [intervalIntegral.integral_of_le hρ0, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
    rw [resCDF_diracRes, ite_eq_right (not_le.mpr hv.2)]
  have h2 : ∫ v in ρ..M.a, resCDF (diracRes ρ hρ0 hρ1) v = M.a - ρ := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    intro v hv
    rw [uIcc_of_le hρa] at hv
    simp only
    rw [resCDF_diracRes, ite_eq_left hv.1]
  rw [h1, h2, zero_add]

/-- **Lemma B.2, second part.** If `ψ_m ≥ 0` on `[a, 1]`, then `H*` is equivalent to `ρ*`. -/
lemma kStar_equiv_rhoStar (hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) :
    EquivRes M (kStar M)
      (diracRes M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le) := by
  have ha := a_pos_of_psi_a_nonneg M (hcov M.a ⟨le_rfl, M.ha1.le⟩)
  have hρ := M.rhoStar_lt_a ha
  obtain ⟨hv, _, h2, _⟩ := corollary2_covered M hcov
  refine ⟨fun v hv' => ?_, ?_⟩
  · rw [resCDF_kStar, HStar_of_rrVStar_le M (hv.le.trans hv'.1), resCDF_diracRes,
      ite_eq_left (hρ.le.trans hv'.1)]
  · rw [integral_resCDF_diracRes _ _ hρ.le, funext (resCDF_kStar M)]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((HStar_continuous M).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_zero] at h2
    linarith

lemma HStar_lt_one_of_lt {v : ℝ} (hv0 : 0 < v) (hv : v < rrVStar M) : HStar M v < 1 := by
  rw [HStar_eq_exp M hv0 hv.le]
  have := HRate_integral_pos M hv0 hv
  rw [Real.exp_lt_one_iff]; linarith

/-- **Theorem 1(iii).** Suppose that `SPA(H)^m` is an equilibrium. If `ψ_m ≥ 0` on `[a, 1]`, then
`H` is equivalent to a public reserve below `a`, namely `ρ*`. Otherwise `H` is not equivalent to
any public reserve, and the highest reserve is `v* > a`. -/
theorem theorem1_iii (M : Market) {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (heq : IsEquilibrium M (fun _ => randSPA κ)) :
    ((∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) → M.rhoStar < M.a ∧
      EquivRes M κ (diracRes M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le)) ∧
    ((¬ ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) →
      (∀ (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1), ¬ EquivRes M κ (diracRes ρ hρ0 hρ1)) ∧
      M.a < rrVStar M ∧ IsLeast {v : ℝ | resCDF κ v = 1} (rrVStar M)) := by
  have hH := (necessity heq).2.2
  have hE : EquivRes M κ (kStar M) := equivRes_kStar_iff.mpr ⟨hH, integral_resCDF_eq_HStar heq⟩
  have hv := rrVStar_mem_Icc M
  constructor
  · intro hcov
    exact ⟨M.rhoStar_lt_a (a_pos_of_psi_a_nonneg M (hcov M.a ⟨le_rfl, M.ha1.le⟩)),
      hE.trans (kStar_equiv_rhoStar hcov)⟩
  · intro hncov
    have hav : M.a < rrVStar M := by
      refine lt_of_le_of_ne hv.1 fun h => hncov fun v hv' => ?_
      exact psi_nonneg_above M ⟨h ▸ hv'.1, hv'.2⟩
    have hlt : ∀ v, M.a < v → v < rrVStar M → 0 < resCDF κ v ∧ resCDF κ v < 1 := fun v h1 h2 => by
      have h0 : 0 < v := M.ha0.trans_lt h1
      rw [hH v ⟨h1.le, h2.le.trans hv.2⟩]
      exact ⟨HStar_pos M h0, HStar_lt_one_of_lt h0 h2⟩
    obtain ⟨w, hw⟩ := exists_between hav
    refine ⟨fun ρ hρ0 hρ1 h => ?_, hav, ?_, fun v h1 => ?_⟩
    · have h1 := h.1 w ⟨hw.1.le, hw.2.le.trans hv.2⟩
      have h2 := hlt w hw.1 hw.2
      rw [h1, resCDF_diracRes] at h2
      split_ifs at h2 <;> linarith [h2.1, h2.2]
    · change resCDF κ (rrVStar M) = 1
      rw [hH _ hv, HStar_rrVStar]
    · by_contra hcon
      push Not at hcon
      obtain ⟨w', hw'⟩ := exists_between (max_lt hav hcon)
      have h2 := hlt w' ((le_max_left _ _).trans_lt hw'.1) hw'.2
      have h3 := resCDF_mono κ ((le_max_right M.a v).trans hw'.1.le)
      have h4 : resCDF κ v = 1 := h1
      linarith [h2.2]

/-- **Corollary 1.** `SPA(ρ)^m` is an equilibrium if and only if `ψ_m` is nonnegative and
nondecreasing on `[a, 1]` and `ρ = ρ*`. -/
theorem corollary1 (M : Market) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsEquilibrium M (spaProfile M ρ hρ0 hρ1) ↔
      (∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) ∧ MonotoneOn M.psi (Icc M.a 1) ∧ ρ = M.rhoStar := by
  constructor
  · intro h
    rw [spaProfile_eq] at h
    have hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v := by
      by_contra hncov
      exact ((theorem1_iii M h).2 hncov).1 ρ hρ0 hρ1 ⟨fun _ _ => rfl, rfl⟩
    have hv := rrVStar_eq_a_of_psi_nonneg M hcov
    obtain ⟨hρ, hE⟩ := (theorem1_iii M h).1 hcov
    refine ⟨hcov, hv ▸ (theorem1_ii M h).1, ?_⟩
    have h1 := hE.1 M.a ⟨le_rfl, M.ha1.le⟩
    rw [resCDF_diracRes, resCDF_diracRes, ite_eq_left hρ.le] at h1
    have hρa : ρ ≤ M.a := by
      by_contra hcon
      rw [ite_eq_right hcon] at h1
      exact zero_ne_one h1
    have h2 := hE.2
    rw [integral_resCDF_diracRes _ _ hρa, integral_resCDF_diracRes _ _ hρ.le] at h2
    linarith
  · rintro ⟨hcov, hpsi, rfl⟩
    have h0 := hcov M.a ⟨le_rfl, M.ha1.le⟩
    exact (theorem1_covered M (a_pos_of_psi_a_nonneg M h0) hpsi h0).isEquilibrium

end CompetingLotteries

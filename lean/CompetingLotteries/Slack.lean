import CompetingLotteries.Theorem2
import CompetingLotteries.Positive

/-!
# Lemma B.5: symmetric deterministic auctions with a slack reserve

Suppose `a > 0`. For `ρ < ρ*` a small reserve increase pays, for `ρ* < ρ < a` a small reserve cut
pays, and at `ρ*` a small reserve increase pays when `(m-2)ρ* + (n-1)ψ_m(a) < 0`. The gain holds
in every sequentially rational continuation, so the profile is not an equilibrium. The last
theorem combines these with Proposition 2 and `theorem1_covered` into Corollary 1 for `m = 2`.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable (M : Market)

/-! ### Reserve increases -/

lemma baseRev_eq_pathRev (P : M.InverseDemand) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ M.a) :
    sellerRev M (SPA ρ hρ0 (hρa.trans M.ha1.le)) (uniformVisit M) 0 =
      pathRev M P.P ρ (1 / (M.m : ℝ)) (1 / (M.m : ℝ)) 0 id := by
  have h := int_sellerRev_symmetric_SPA M P ρ hρ0 (hρa.trans_lt M.ha1)
  dsimp only at h
  rw [h, max_eq_right hρa, M.hF_a, sub_zero]

/-- If the revenue of a reserve increase that leaves traffic `t₀` exceeds base revenue, then the
reserve that induces this traffic gains in every continuation. -/
lemma gains_of_increase (P : M.InverseDemand) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ M.a) {t0 : ℝ}
    (ht0 : 0 ≤ t0) (ht1 : t0 ≤ 1 / (M.m : ℝ))
    (hlt : pathRev M P.P ρ (1 / (M.m : ℝ)) (1 / (M.m : ℝ)) 0 id < reserveIncreaseRev M P.P ρ t0) :
    ∃ (r : ℝ) (hrρ : ρ ≤ r) (hr1 : r ≤ 1),
      GainsAlways M ρ hρ0 (hρa.trans M.ha1.le) (SPA r (hρ0.trans hrρ) hr1) := by
  have hle : t0 ≤ (1 - M.F (max ρ M.a)) / (M.m : ℝ) := by
    rw [max_eq_right hρa, M.hF_a, sub_zero]; exact ht1
  obtain ⟨r, hrρ, hr1, θ, hSR, _, _, hrev, _⟩ :=
    reserveIncrease_realized_by_SPA M P hρ0 (hρa.trans_lt M.ha1) ht0 hle
  refine ⟨r, hrρ, hr1, gainsAlways_of_gain (θb := uniformVisit M) hSR
    (prop1_symmetric M ρ hρ0 _).1 ?_⟩
  rw [baseRev_eq_pathRev M P hρ0 hρa, hrev, max_eq_right hρa, M.hF_a, sub_zero]
  exact hlt

/-- The boundary term of the reserve-increase revenue per unit of reserve. -/
noncomputable def bdry (t : ℝ) : ℝ := t * (1 - (1 - t) / ((M.m : ℝ) - 1)) ^ (M.n - 1)

lemma reserveIncreaseRev_shift (P : M.InverseDemand) (ρ t : ℝ) :
    reserveIncreaseRev M P.P ρ t =
      reserveIncreaseRev M P.P M.rhoStar t + (M.n : ℝ) * (ρ - M.rhoStar) * bdry M t := by
  unfold reserveIncreaseRev pathRev bdry; ring

lemma reserveIncreaseRev_end (P : M.InverseDemand) (ρ : ℝ) :
    reserveIncreaseRev M P.P ρ (1 / (M.m : ℝ)) =
      pathRev M P.P ρ (1 / (M.m : ℝ)) (1 / (M.m : ℝ)) 0 id := by
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hq : (1 - 1 / (M.m : ℝ)) / ((M.m : ℝ) - 1) = 1 / (M.m : ℝ) := by
    field_simp [hm.ne', hm1.ne']
  unfold reserveIncreaseRev pathRev
  simp only [hq]
  have : (∫ q in (0 : ℝ)..(1 / (M.m : ℝ)),
        M.cournotRev P.P (reserveIncreasePath (1 / (M.m : ℝ)) q) q * M.W q) =
      ∫ q in (0 : ℝ)..(1 / (M.m : ℝ)), M.cournotRev P.P (id q) q * M.W q := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (by positivity)] at hq
    dsimp only [reserveIncreasePath, id]
    rw [min_eq_left hq.2]
  rw [this]

lemma bdry_hasDerivAt (t : ℝ) :
    HasDerivAt (bdry M) ((1 - (1 - t) / ((M.m : ℝ) - 1)) ^ (M.n - 1) +
      t * (((M.n - 1 : ℕ) : ℝ) * (1 - (1 - t) / ((M.m : ℝ) - 1)) ^ (M.n - 1 - 1) *
        (1 / ((M.m : ℝ) - 1)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - (1 - s) / ((M.m : ℝ) - 1)) (1 / ((M.m : ℝ) - 1)) t := by
    have : HasDerivAt (fun s : ℝ => 1 - (1 - s) / ((M.m : ℝ) - 1)) (-(-1 / ((M.m : ℝ) - 1))) t :=
      (((hasDerivAt_id' t).const_sub 1).div_const ((M.m : ℝ) - 1)).const_sub 1
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (bdry M) _ t := (hasDerivAt_id' t).mul (h1.pow (M.n - 1))
  exact h2.congr_deriv (by simp only [one_mul])

/-- For `ρ < ρ*`, small reserve increases raise revenue. -/
lemma increase_gain_of_lt_rhoStar (P : M.InverseDemand) {ρ : ℝ} (hρ : ρ < M.rhoStar) :
    ∃ t0 ∈ Ioo (0 : ℝ) (1 / (M.m : ℝ)),
      pathRev M P.P ρ (1 / (M.m : ℝ)) (1 / (M.m : ℝ)) 0 id < reserveIncreaseRev M P.P ρ t0 := by
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn := M.n_pos_real
  have hn1 := M.n_sub_one_pos_real
  have hinv : 0 < 1 / (M.m : ℝ) := by positivity
  let g : ℝ × ℝ → ℝ := fun p =>
    (P.P p.2 + p.1 * (-1 / M.f (P.P p.2))) * (1 - (p.2 - p.1) / ((M.m : ℝ) - 1)) ^ (M.n - 2)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) (1 / (M.m : ℝ)) ×ˢ Icc (0 : ℝ) 1) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.add
      · exact P.hP_cont.comp continuousOn_snd (fun p hp => hp.2)
      · apply ContinuousOn.mul continuousOn_fst
        apply ContinuousOn.div continuousOn_const
        · exact M.hf_cont.comp (P.hP_cont.comp continuousOn_snd (fun p hp => hp.2))
            (fun p hp => P.hP_mem p.2 hp.2)
        · intro p hp; exact (M.hf_pos _ (P.hP_mem p.2 hp.2)).ne'
    · exact (continuousOn_const.sub ((continuousOn_snd.sub continuousOn_fst).div_const _)).pow _
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_cont
  -- an upper bound for the derivative, continuous and negative at `1/m`
  let bd' : ℝ → ℝ := fun t => (1 - (1 - t) / ((M.m : ℝ) - 1)) ^ (M.n - 1) +
      t * (((M.n - 1 : ℕ) : ℝ) * (1 - (1 - t) / ((M.m : ℝ) - 1)) ^ (M.n - 1 - 1) *
        (1 / ((M.m : ℝ) - 1)))
  let U : ℝ → ℝ := fun t =>
    (M.n : ℝ) * (M.rhoStar * ((M.m : ℝ) - 2) * ((1 - t) / ((M.m : ℝ) - 1) - t) *
        (1 - (1 - t) / ((M.m : ℝ) - 1)) ^ (M.n - 2)) +
      ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) * (C * |1 - (M.m : ℝ) * t|) +
      (M.n : ℝ) * (ρ - M.rhoStar) * bd' t
  have hU_cont : Continuous U := by fun_prop
  have hq1 : (1 - 1 / (M.m : ℝ)) / ((M.m : ℝ) - 1) = 1 / (M.m : ℝ) := by
    field_simp [hm.ne', hm1.ne']
  have hA0 : 0 < 1 - 1 / (M.m : ℝ) := by
    rw [sub_pos, div_lt_one hm]; linarith
  have hU_neg : U (1 / (M.m : ℝ)) < 0 := by
    have hbd : 0 < bd' (1 / (M.m : ℝ)) := by
      simp only [bd', hq1]; positivity
    have h1 : 1 - (M.m : ℝ) * (1 / (M.m : ℝ)) = 0 := by field_simp [hm.ne']; ring
    have : U (1 / (M.m : ℝ)) = (M.n : ℝ) * (ρ - M.rhoStar) * bd' (1 / (M.m : ℝ)) := by
      simp only [U, hq1, h1, abs_zero, sub_self]; ring
    rw [this]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn (by linarith)) hbd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hU_cont.continuousAt.eventually (Iio_mem_nhds hU_neg))
  set c := max (1 / (2 * (M.m : ℝ))) (1 / (M.m : ℝ) - δ / 2) with hc
  have hc_lt : c < 1 / (M.m : ℝ) := by
    refine max_lt ?_ (by linarith)
    rw [div_lt_div_iff₀ (by positivity) hm]; linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hderiv : ∀ s ∈ Ioo c (1 / (M.m : ℝ)),
      deriv (fun u => reserveIncreaseRev M P.P ρ u) s < 0 := by
    intro s hs
    have hs0 : 0 < s := hc_pos.trans hs.1
    have hfun : (fun u => reserveIncreaseRev M P.P ρ u) = fun u =>
        reserveIncreaseRev M P.P M.rhoStar u + (M.n : ℝ) * (ρ - M.rhoStar) * bdry M u :=
      funext fun u => reserveIncreaseRev_shift M P ρ u
    have hd : HasDerivAt (fun u =>
        reserveIncreaseRev M P.P M.rhoStar u + (M.n : ℝ) * (ρ - M.rhoStar) * bdry M u) _ s :=
      (reserveIncreaseRev_hasDerivAt M P ⟨hs0, hs.2⟩).add
        ((bdry_hasDerivAt M s).const_mul ((M.n : ℝ) * (ρ - M.rhoStar)))
    rw [hfun, hd.deriv]
    have hUs : U s < 0 := by
      refine hball ?_
      rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
      have := (le_max_right (1 / (2 * (M.m : ℝ))) (1 / (M.m : ℝ) - δ / 2)).trans_lt hs.1
      linarith
    have hms : (M.m : ℝ) * s ≤ 1 := by
      have := hs.2.le; rw [le_div_iff₀ hm] at this; linarith
    have hint : ∫ z in ((M.m : ℝ) * s)..1,
        (P.P z + s * (-1 / M.f (P.P z))) * (1 - (z - s) / ((M.m : ℝ) - 1)) ^ (M.n - 2) ≤
          C * |1 - (M.m : ℝ) * s| := by
      refine (le_abs_self _).trans ?_
      refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => g (s, z))
        fun z hz => hC (s, z) ⟨⟨hs0.le, hs.2.le⟩, ?_⟩
      rw [uIoc_of_le hms] at hz
      exact ⟨(mul_nonneg hm.le hs0.le).trans hz.1.le, hz.2⟩
    have hK : 0 ≤ (M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) := by positivity
    have := mul_le_mul_of_nonneg_left hint hK
    simp only [U, bd'] at hUs
    linarith
  have hcontOn : ContinuousOn (fun u => reserveIncreaseRev M P.P ρ u) (Icc c (1 / (M.m : ℝ))) := by
    have hfun : (fun u => reserveIncreaseRev M P.P ρ u) = fun u =>
        reserveIncreaseRev M P.P M.rhoStar u + (M.n : ℝ) * (ρ - M.rhoStar) * bdry M u :=
      funext fun u => reserveIncreaseRev_shift M P ρ u
    rw [hfun]
    have hb : Continuous (bdry M) := by unfold bdry; fun_prop
    exact ((reserveIncreaseRev_continuousOn M P).mono (Icc_subset_Icc_left hc_pos.le)).add
      (continuous_const.mul hb).continuousOn
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc c (1 / (M.m : ℝ))) hcontOn
    (fun s hs => by rw [interior_Icc] at hs; exact hderiv s hs)
  refine ⟨(c + 1 / (M.m : ℝ)) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← reserveIncreaseRev_end]
  exact hanti ⟨by linarith, by linarith⟩ ⟨hc_lt.le, le_rfl⟩ (by linarith)

/-! ### Reserve cuts -/

lemma revIntegrand_intervalIntegrable (mech : HierarchicalMech) (θ : VisitStrategy M)
    (j : Fin M.m) :
    IntervalIntegrable (fun v => payment M mech (effDist M θ j) v * θ.θ j v * M.f v)
      volume M.a 1 := by
  have hmono := vs_effDist_monotoneOn θ j
  have hnn : ∀ v ≤ 1, 0 ≤ effDist M θ j v := fun v hv => effDist_nonneg θ j hv
  have hle : ∀ v ≤ 1, effDist M θ j v ≤ 1 := fun v hv => effDist_le_one θ j hv
  have hw_on : IntegrableOn (fun v => θ.θ j v * M.f v) (Ioc M.a 1) volume :=
    (θ.mul_f_intervalIntegrable j M.ha1.le le_rfl).1
  have hxm : AEStronglyMeasurable (alloc M mech (effDist M θ j)) (volume.restrict (Ioc M.a 1)) :=
    (alloc_intervalIntegrable M mech _ hmono hnn M.ha1.le le_rfl).1.aestronglyMeasurable
  have hsm : AEStronglyMeasurable (surplus M mech (effDist M θ j))
      (volume.restrict (Ioc M.a 1)) :=
    ((surplus_continuousOn M mech _ hmono hnn hle).mono
      (fun v (hv : v ∈ Ioc M.a 1) => hv.2)).aestronglyMeasurable measurableSet_Ioc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le M.ha1.le]
  have hpm : AEStronglyMeasurable (payment M mech (effDist M θ j))
      (volume.restrict (Ioc M.a 1)) :=
    ((continuousOn_id.aestronglyMeasurable measurableSet_Ioc).mul hxm).sub hsm
  refine hw_on.mono' ((hpm.mul hw_on.aestronglyMeasurable).congr
    (Eventually.of_forall fun v => by simp only [Pi.mul_apply]; ring)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun v hv => ?_
  have hv0 : 0 ≤ v := M.ha0.trans hv.1.le
  obtain ⟨h0, h1, h2⟩ := payment_bounds_on_unit M mech θ j ⟨hv0, hv.2⟩
  have h3 := alloc_le_one M mech _ hnn hle hv.2
  have hw0 : 0 ≤ θ.θ j v * M.f v := mul_nonneg (θ.hnonneg j v) (M.f_nonneg_Iic hv.2)
  rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_nonneg hw0]
  exact mul_le_of_le_one_left hw0 (by linarith)

/-- The deviating seller's effective distribution at types below `a` after a cut with cutoff `w`. -/
noncomputable def phiA (w : ℝ) : ℝ := (1 - 1 / (M.m : ℝ)) * (1 - M.F w)

/-- Lower bound for the gain from a cut with cutoff `w`, per bidder and per captured buyer. -/
noncomputable def cutK (ρ w : ℝ) : ℝ :=
  (M.a * phiA M w ^ (M.n - 1) - (w - ρ) * M.A w ^ (M.n - 1)) -
    1 / (M.m : ℝ) * (w * M.A w ^ (M.n - 1) - (M.a - ρ) * M.A M.a ^ (M.n - 1)) -
    (1 - M.F w) / (M.m : ℝ) *
      ((w - ρ) * (((M.n - 1 : ℕ) : ℝ) * M.A w ^ (M.n - 1 - 1) / (M.m : ℝ)))

lemma F1Lt_below {w v : ℝ} (hv : v ≤ M.a) : F1Lt M w v = phiA M w := by
  rw [F1Lt_eq, M.hF_below v hv, add_zero]; rfl

lemma A_monotoneOn_Iic : MonotoneOn M.A (Iic 1) := by
  intro x hx y hy hxy
  have := M.F_monotoneOn_Iic hx hy hxy
  unfold Market.A
  have h : (1 - M.F y) / (M.m : ℝ) ≤ (1 - M.F x) / (M.m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) M.m_pos_real.le
  linarith

lemma F1Lt_mono {w v₁ v₂ : ℝ} (h : v₁ ≤ v₂) (h2 : v₂ ≤ 1) : F1Lt M w v₁ ≤ F1Lt M w v₂ := by
  have := M.F_monotoneOn_Iic (h.trans h2) h2 h
  rw [F1Lt_eq, F1Lt_eq]; linarith

lemma F1Lt_pow_intervalIntegrable (w : ℝ) {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    IntervalIntegrable (fun t => F1Lt M w t ^ (M.n - 1)) volume u v :=
  (((F1Lt_continuousOn_v M w).pow _).mono (fun t ht => by
    rcases le_total u v with h | h
    · rw [uIcc_of_le h] at ht; exact ht.2.trans hv
    · rw [uIcc_of_ge h] at ht; exact ht.2.trans hu)).intervalIntegrable

lemma A_pow_intervalIntegrable {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    IntervalIntegrable (fun t => M.A t ^ (M.n - 1)) volume u v :=
  ((M.A_continuousOn_Iic.pow _).mono (fun t ht => by
    rcases le_total u v with h | h
    · rw [uIcc_of_le h] at ht; exact ht.2.trans hv
    · rw [uIcc_of_ge h] at ht; exact ht.2.trans hu)).intervalIntegrable

/-- For each cutoff `w` slightly above `a` there is a reserve `r₁ < ρ` that induces it. -/
lemma exists_reserve_of_cutoff {ρ w : ℝ} (hρa : ρ < M.a) (hw : w ∈ Ioo M.a 1)
    (hle : (w - ρ) * M.A w ^ (M.n - 1) ≤ M.a * phiA M w ^ (M.n - 1)) :
    ∃ r₁, 0 ≤ r₁ ∧ r₁ < ρ ∧ hLt M ρ r₁ w = 0 := by
  have hN : M.n - 1 ≠ 0 := by have := M.hn; omega
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hF1 : M.F w < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn ⟨hw.1.le, hw.2.le⟩ ⟨M.ha1.le, le_rfl⟩ hw.2
  have hc : 0 < 1 - 1 / (M.m : ℝ) := by
    rw [sub_pos, div_lt_one hm]; linarith
  have hφ : 0 < phiA M w := mul_pos hc (by linarith)
  have hφN : 0 < phiA M w ^ (M.n - 1) := pow_pos hφ _
  have hF0 : 0 < M.F w := by
    rw [← M.hF_a]; exact M.F_strictMonoOn ⟨le_rfl, M.ha1.le⟩ ⟨hw.1.le, hw.2.le⟩ hw.1
  have hφA : phiA M w < M.A w := by
    rw [← F1Lt_self M w, F1Lt_eq]; unfold phiA; linarith
  set I := ∫ v in M.a..w, F1Lt M w v ^ (M.n - 1) with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hw.1.le fun v hv =>
    pow_nonneg (F1Lt_mem_Icc M hv.2 hw.2.le).1 _
  have hI1 : I ≤ (w - M.a) * M.A w ^ (M.n - 1) := by
    calc I ≤ ∫ _ in M.a..w, M.A w ^ (M.n - 1) := by
          refine intervalIntegral.integral_mono_on hw.1.le
            (F1Lt_pow_intervalIntegrable M w M.ha1.le hw.2.le) intervalIntegrable_const fun v hv => ?_
          refine pow_le_pow_left₀ (F1Lt_mem_Icc M hv.2 hw.2.le).1 ?_ _
          rw [← F1Lt_self M w]; exact F1Lt_mono M hv.2 hw.2.le
      _ = _ := by simp
  set D := ((w - ρ) * M.A w ^ (M.n - 1) - I) / phiA M w ^ (M.n - 1) with hD
  have hDmul : D * phiA M w ^ (M.n - 1) = (w - ρ) * M.A w ^ (M.n - 1) - I :=
    div_mul_cancel₀ _ hφN.ne'
  have hDa : D ≤ M.a := by
    rw [hD, div_le_iff₀ hφN]; linarith
  have hDρ : M.a - ρ < D := by
    rw [hD, lt_div_iff₀ hφN]
    have h1 : phiA M w ^ (M.n - 1) < M.A w ^ (M.n - 1) := pow_lt_pow_left₀ hφA hφ.le hN
    nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.mpr hρa)]
  refine ⟨M.a - D, by linarith, by linarith, ?_⟩
  have hr1 : M.a - D ≤ M.a := by linarith
  unfold hLt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (F1Lt_pow_intervalIntegrable M w (hr1.trans M.ha1.le) M.ha1.le)
    (F1Lt_pow_intervalIntegrable M w M.ha1.le hw.2.le)]
  have : ∫ v in (M.a - D)..M.a, F1Lt M w v ^ (M.n - 1) = D * phiA M w ^ (M.n - 1) := by
    rw [intervalIntegral.integral_congr (g := fun _ => phiA M w ^ (M.n - 1))]
    · simp
    · intro v hv
      rw [uIcc_of_le hr1] at hv
      dsimp only
      rw [F1Lt_below M hv.2]
  rw [this, hDmul]; ring

/-- Revenue comparison for a reserve cut with cutoff `w`. -/
lemma cut_revenue_bound {ρ w r₁ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ < M.a) (hw : w ∈ Ioo M.a 1)
    (hr0 : 0 ≤ r₁) (hrρ : r₁ < ρ) (hzero : hLt M ρ r₁ w = 0) :
    (M.n : ℝ) * (M.F w * cutK M ρ w) ≤
      sellerRev M (SPA r₁ hr0 (hrρ.le.trans (hρa.le.trans M.ha1.le))) (cutoffLtVisit M w) 0 -
      sellerRev M (SPA ρ hρ0 (hρa.le.trans M.ha1.le)) (uniformVisit M) 0 := by
  have hm := M.m_pos_real
  have haw := hw.1.le
  have hw1 := hw.2.le
  have hF0 : 0 < M.F w := by
    rw [← M.hF_a]; exact M.F_strictMonoOn ⟨le_rfl, M.ha1.le⟩ ⟨haw, hw1⟩ hw.1
  have hF1 := (M.F_mem_Icc_Iic hw1).2
  set S := (w - ρ) * M.A w ^ (M.n - 1) with hS
  have hSint : ∫ t in r₁..w, F1Lt M w t ^ (M.n - 1) = S := by
    unfold hLt at hzero; linarith
  set Sb := ∫ t in ρ..w, M.A t ^ (M.n - 1) with hSb
  set pd := payment M (SPA r₁ hr0 (hrρ.le.trans (hρa.le.trans M.ha1.le)))
    (effDist M (cutoffLtVisit M w) 0) with hpd
  set pb := payment M (SPA ρ hρ0 (hρa.le.trans M.ha1.le)) (effDist M (uniformVisit M) 0) with hpb
  -- surplus and payment of the deviating seller
  have hsd : ∀ v, M.a ≤ v → v ≤ 1 →
      surplus M (SPA r₁ hr0 (hrρ.le.trans (hρa.le.trans M.ha1.le)))
        (effDist M (cutoffLtVisit M w) 0) v =
      ∫ t in r₁..v, effDist M (cutoffLtVisit M w) 0 t ^ (M.n - 1) := by
    intro v hv hv1
    rw [surplus_SPA_eq M _ _ _ _ (vs_effDist_monotoneOn _ _) (fun u hu => effDist_nonneg _ _ hu)
      (M.ha0.trans hv) hv1, max_eq_left (by linarith)]
  have hdint : ∀ v ≤ w, r₁ ≤ v → ∫ t in r₁..v, effDist M (cutoffLtVisit M w) 0 t ^ (M.n - 1) =
      ∫ t in r₁..v, F1Lt M w t ^ (M.n - 1) := by
    intro v hv hrv
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hrv] at ht
    rw [effDist_cutoffLtVisit_zero M hw1 (ht.2.trans (hv.trans hw1)), ite_eq_left (ht.2.trans hv)]
  have hsb : ∀ v, M.a ≤ v → v ≤ 1 →
      surplus M (SPA ρ hρ0 (hρa.le.trans M.ha1.le)) (effDist M (uniformVisit M) 0) v =
      ∫ t in ρ..v, M.A t ^ (M.n - 1) := by
    intro v hv hv1
    rw [surplus_SPA_eq M _ _ _ _ (vs_effDist_monotoneOn _ _) (fun u hu => effDist_nonneg _ _ hu)
      (M.ha0.trans hv) hv1, max_eq_left (by linarith)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    rw [effDist_uniformVisit M 0 (ht.2.trans hv1)]
  have hpd1 : ∀ v ∈ Ioo M.a w, M.a * phiA M w ^ (M.n - 1) - S ≤ pd v := by
    intro v hv
    have hv1 : v ≤ 1 := hv.2.le.trans hw1
    have hrv : r₁ ≤ v := by linarith [hv.1]
    simp only [hpd, payment]
    rw [hsd v hv.1.le hv1, hdint v hv.2.le hrv, alloc_SPA, ite_eq_right (not_lt.mpr hrv),
      effDist_cutoffLtVisit_zero M hw1 hv1, ite_eq_left hv.2.le]
    have h1 : ∫ t in r₁..v, F1Lt M w t ^ (M.n - 1) ≤ S := by
      rw [← hSint, ← intervalIntegral.integral_add_adjacent_intervals
        (F1Lt_pow_intervalIntegrable M w (hrv.trans hv1) hv1)
        (F1Lt_pow_intervalIntegrable M w hv1 hw1)]
      have : 0 ≤ ∫ t in v..w, F1Lt M w t ^ (M.n - 1) :=
        intervalIntegral.integral_nonneg hv.2.le fun t ht =>
          pow_nonneg (F1Lt_mem_Icc M ht.2 hw1).1 _
      linarith
    have hφ0 : 0 ≤ phiA M w := by
      rw [← F1Lt_below M le_rfl]; exact (F1Lt_mem_Icc M haw hw1).1
    have h2 : phiA M w ^ (M.n - 1) ≤ F1Lt M w v ^ (M.n - 1) := by
      refine pow_le_pow_left₀ hφ0 ?_ _
      rw [← F1Lt_below M le_rfl]; exact F1Lt_mono M hv.1.le hv1
    have h3 := mul_le_mul hv.1.le h2 (pow_nonneg hφ0 _) (M.ha0.trans hv.1.le)
    linarith
  have hpb1 : ∀ v ∈ Ioo M.a w,
      pb v ≤ w * M.A w ^ (M.n - 1) - (M.a - ρ) * M.A M.a ^ (M.n - 1) := by
    intro v hv
    have hv1 : v ≤ 1 := hv.2.le.trans hw1
    simp only [hpb, payment]
    rw [hsb v hv.1.le hv1, alloc_SPA, ite_eq_right (not_lt.mpr (by linarith [hv.1])),
      effDist_uniformVisit M 0 hv1]
    have h1 : (M.a - ρ) * M.A M.a ^ (M.n - 1) ≤ ∫ t in ρ..v, M.A t ^ (M.n - 1) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (A_pow_intervalIntegrable M (hρa.le.trans M.ha1.le) M.ha1.le)
        (A_pow_intervalIntegrable M M.ha1.le hv1)]
      have h2 : 0 ≤ ∫ t in M.a..v, M.A t ^ (M.n - 1) :=
        intervalIntegral.integral_nonneg hv.1.le fun t ht =>
          pow_nonneg (M.A_mem_Icc (ht.2.trans hv1)).1 _
      have h3 : ∫ t in ρ..M.a, M.A t ^ (M.n - 1) = (M.a - ρ) * M.A M.a ^ (M.n - 1) := by
        rw [intervalIntegral.integral_congr (g := fun _ => M.A M.a ^ (M.n - 1))]
        · simp
        · intro t ht
          rw [uIcc_of_le hρa.le] at ht
          dsimp only [Market.A]
          rw [M.hF_below t ht.2, M.hF_a]
      linarith
    have h4 : v * M.A v ^ (M.n - 1) ≤ w * M.A w ^ (M.n - 1) :=
      mul_le_mul hv.2.le (pow_le_pow_left₀ (M.A_mem_Icc hv1).1
        (A_monotoneOn_Iic M hv1 hw1 hv.2.le) _) (pow_nonneg (M.A_mem_Icc hv1).1 _)
        (M.ha0.trans haw)
    linarith
  have hdiff : ∀ v ∈ Ioo w 1, pd v = pb v + (Sb - S) := by
    intro v hv
    have hav : M.a ≤ v := haw.trans hv.1.le
    have hv1 := hv.2.le
    simp only [hpb, hpd, payment]
    rw [hsd v hav hv1, hsb v hav hv1, alloc_SPA, alloc_SPA,
      ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
      effDist_uniformVisit M 0 hv1, effDist_cutoffLtVisit_zero M hw1 hv1,
      ite_eq_right (not_le.mpr hv.1)]
    have hcont : ContinuousOn (fun t => effDist M (cutoffLtVisit M w) 0 t ^ (M.n - 1)) (Iic 1) :=
      (effDist_continuousOn _ _).pow _
    have hii : ∀ {x y : ℝ}, x ≤ y → y ≤ 1 → IntervalIntegrable
        (fun t => effDist M (cutoffLtVisit M w) 0 t ^ (M.n - 1)) volume x y := fun hxy hy =>
      (hcont.mono (by rw [uIcc_of_le hxy]; exact fun t ht => ht.2.trans hy)).intervalIntegrable
    have hrw : r₁ ≤ w := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii hrw hw1) (hii hv.1.le hv1),
      hdint w le_rfl hrw, hSint,
      ← intervalIntegral.integral_add_adjacent_intervals
        (A_pow_intervalIntegrable M (hρa.le.trans M.ha1.le) hw1)
        (A_pow_intervalIntegrable M hw1 hv1),
      intervalIntegral_congr_Ioo hv.1.le (g := fun t => M.A t ^ (M.n - 1)) (fun t ht => by
        rw [effDist_cutoffLtVisit_zero M hw1 (ht.2.le.trans hv1), ite_eq_right (not_le.mpr ht.1)])]
    ring
  -- integrate
  have hfint : ∀ {x y : ℝ}, x ≤ 1 → y ≤ 1 → IntervalIntegrable M.f volume x y :=
    fun hx hy => M.f_intervalIntegrable hx hy
  have hId := revIntegrand_intervalIntegrable M
    (SPA r₁ hr0 (hrρ.le.trans (hρa.le.trans M.ha1.le))) (cutoffLtVisit M w) 0
  have hIb := revIntegrand_intervalIntegrable M
    (SPA ρ hρ0 (hρa.le.trans M.ha1.le)) (uniformVisit M) 0
  rw [← hpd] at hId
  rw [← hpb] at hIb
  have hsub1 : uIcc M.a w ⊆ uIcc M.a 1 := by
    rw [uIcc_of_le haw, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc_right hw1
  have hsub2 : uIcc w 1 ⊆ uIcc M.a 1 := by
    rw [uIcc_of_le hw1, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc_left haw
  have e1 : (M.a * phiA M w ^ (M.n - 1) - S) * M.F w ≤
      ∫ v in M.a..w, pd v * (cutoffLtVisit M w).θ 0 v * M.f v := by
    have : (M.a * phiA M w ^ (M.n - 1) - S) * M.F w =
        ∫ v in M.a..w, (M.a * phiA M w ^ (M.n - 1) - S) * M.f v := by
      rw [intervalIntegral.integral_const_mul, M.integral_f M.ha1.le hw1, M.hF_a, sub_zero]
    rw [this]
    refine intervalIntegral.integral_mono_on_of_le_Ioo haw ((hfint M.ha1.le hw1).const_mul _)
      (hId.mono_set hsub1) fun v hv => ?_
    have : (cutoffLtVisit M w).θ 0 v = 1 := by simp [cutoffLtVisit, hv.2]
    rw [this, mul_one]
    exact mul_le_mul_of_nonneg_right (hpd1 v hv) (M.f_nonneg_Iic (hv.2.le.trans hw1))
  have e2 : ∫ v in M.a..w, pb v * (uniformVisit M).θ 0 v * M.f v ≤
      1 / (M.m : ℝ) * (w * M.A w ^ (M.n - 1) - (M.a - ρ) * M.A M.a ^ (M.n - 1)) * M.F w := by
    have : 1 / (M.m : ℝ) * (w * M.A w ^ (M.n - 1) - (M.a - ρ) * M.A M.a ^ (M.n - 1)) * M.F w =
        ∫ v in M.a..w,
          1 / (M.m : ℝ) * (w * M.A w ^ (M.n - 1) - (M.a - ρ) * M.A M.a ^ (M.n - 1)) * M.f v := by
      rw [intervalIntegral.integral_const_mul, M.integral_f M.ha1.le hw1, M.hF_a, sub_zero]
    rw [this]
    refine intervalIntegral.integral_mono_on_of_le_Ioo haw (hIb.mono_set hsub1)
      ((hfint M.ha1.le hw1).const_mul _) fun v hv => ?_
    refine mul_le_mul_of_nonneg_right ?_ (M.f_nonneg_Iic (hv.2.le.trans hw1))
    have : (uniformVisit M).θ 0 v = 1 / (M.m : ℝ) := rfl
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_left (hpb1 v hv) (by positivity)
  have e3 : ∫ v in w..1, pd v * (cutoffLtVisit M w).θ 0 v * M.f v =
      (∫ v in w..1, pb v * (uniformVisit M).θ 0 v * M.f v) +
        1 / (M.m : ℝ) * (Sb - S) * (1 - M.F w) := by
    have : 1 / (M.m : ℝ) * (Sb - S) * (1 - M.F w) =
        ∫ v in w..1, 1 / (M.m : ℝ) * (Sb - S) * M.f v := by
      rw [intervalIntegral.integral_const_mul, M.integral_f hw1 le_rfl, M.hF_1]
    rw [this, ← intervalIntegral.integral_add (hIb.mono_set hsub2)
      ((hfint hw1 le_rfl).const_mul _)]
    refine intervalIntegral_congr_Ioo hw1 fun v hv => ?_
    have h1 : (uniformVisit M).θ 0 v = 1 / (M.m : ℝ) := rfl
    have h2 : (cutoffLtVisit M w).θ 0 v = 1 / (M.m : ℝ) := by
      simp [cutoffLtVisit, not_lt.mpr hv.1.le]
    rw [h1, h2, hdiff v hv]; ring
  -- the loss from inframarginal visitors
  have hA0 := (M.A_mem_Icc M.ha1.le).1
  have hAw := (M.A_mem_Icc hw1).1
  have hAa : M.A M.a ≤ M.A w := A_monotoneOn_Iic M M.ha1.le hw1 haw
  have hSbge : (w - ρ) * M.A M.a ^ (M.n - 1) ≤ Sb := by
    have : (w - ρ) * M.A M.a ^ (M.n - 1) = ∫ _ in ρ..w, M.A M.a ^ (M.n - 1) := by simp
    rw [this]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (A_pow_intervalIntegrable M (hρa.le.trans M.ha1.le) hw1) fun t ht => ?_
    refine pow_le_pow_left₀ hA0 ?_ _
    unfold Market.A
    rw [M.hF_a]
    have := (M.F_mem_Icc_Iic (ht.2.trans hw1)).1
    have h : (1 - M.F t) / (M.m : ℝ) ≤ (1 - 0) / (M.m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hm.le
    linarith
  have hpowdiff : M.A w ^ (M.n - 1) - M.A M.a ^ (M.n - 1) ≤
      ((M.n - 1 : ℕ) : ℝ) * M.A w ^ (M.n - 1 - 1) * (M.F w / (M.m : ℝ)) := by
    have h1 : M.A w - M.A M.a = M.F w / (M.m : ℝ) := by
      unfold Market.A; rw [M.hF_a]; ring
    rw [← h1]
    have h := (Commute.all (M.A w) (M.A M.a)).mul_geom_sum₂ (M.n - 1)
    rw [← h, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    calc ∑ i ∈ Finset.range (M.n - 1), M.A w ^ i * M.A M.a ^ (M.n - 1 - 1 - i)
        ≤ ∑ i ∈ Finset.range (M.n - 1), M.A w ^ (M.n - 1 - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i + (M.n - 1 - 1 - i) = M.n - 1 - 1 := by
            have := Finset.mem_range.mp hi; omega
          rw [← hi', pow_add, hi']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hAa _) (pow_nonneg hAw _)
      _ = _ := by simp
  have hloss : -((1 - M.F w) / (M.m : ℝ) * ((w - ρ) *
      (((M.n - 1 : ℕ) : ℝ) * M.A w ^ (M.n - 1 - 1) * (M.F w / (M.m : ℝ))))) ≤
      1 / (M.m : ℝ) * (Sb - S) * (1 - M.F w) := by
    have h1 : -((w - ρ) * (((M.n - 1 : ℕ) : ℝ) * M.A w ^ (M.n - 1 - 1) * (M.F w / (M.m : ℝ)))) ≤
        Sb - S := by
      have := mul_le_mul_of_nonneg_left hpowdiff (by linarith : 0 ≤ w - ρ)
      rw [mul_sub] at this
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (div_nonneg (by linarith : 0 ≤ 1 - M.F w) hm.le)
    calc _ = _ := by rw [mul_neg]
      _ ≤ _ := h2
      _ = _ := by ring
  have hK : M.F w * cutK M ρ w = (M.a * phiA M w ^ (M.n - 1) - S) * M.F w -
      1 / (M.m : ℝ) * (w * M.A w ^ (M.n - 1) - (M.a - ρ) * M.A M.a ^ (M.n - 1)) * M.F w -
      (1 - M.F w) / (M.m : ℝ) * ((w - ρ) *
        (((M.n - 1 : ℕ) : ℝ) * M.A w ^ (M.n - 1 - 1) * (M.F w / (M.m : ℝ)))) := by
    unfold cutK; rw [← hS]; ring
  unfold sellerRev
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ M.n_pos_real.le
  rw [← hpd, ← hpb, hK,
    ← intervalIntegral.integral_add_adjacent_intervals (hId.mono_set hsub1) (hId.mono_set hsub2),
    ← intervalIntegral.integral_add_adjacent_intervals (hIb.mono_set hsub1) (hIb.mono_set hsub2)]
  linarith

lemma rhoStar_lt_iff {ρ : ℝ} : M.rhoStar < ρ ↔
    ((M.n : ℝ) - 1) * (M.a - ρ) < ρ * ((M.m : ℝ) - 1) ^ 2 := by
  have hn1 := M.n_sub_one_pos_real
  have : 0 < ((M.m : ℝ) - 1) ^ 2 + ((M.n : ℝ) - 1) := by positivity
  unfold Market.rhoStar
  rw [div_lt_iff₀ this]
  constructor <;> intro h <;> linarith

/-- For `ρ* < ρ < a`, a small reserve cut gains in every continuation. -/
theorem prop2_cut {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρs : M.rhoStar < ρ) (hρa : ρ < M.a) :
    ∃ (r₁ : ℝ) (h0 : 0 ≤ r₁) (hr : r₁ < ρ),
      GainsAlways M ρ hρ0 (hρa.le.trans M.ha1.le)
        (SPA r₁ h0 (hr.le.trans (hρa.le.trans M.ha1.le))) := by
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hρpos : 0 < ρ := M.rhoStar_nonneg.trans_lt hρs
  have hc : 0 < 1 - 1 / (M.m : ℝ) := by rw [sub_pos, div_lt_one hm]; linarith
  have hAa : M.A M.a = 1 - 1 / (M.m : ℝ) := by unfold Market.A; rw [M.hF_a, sub_zero]
  have hφa : phiA M M.a = 1 - 1 / (M.m : ℝ) := by unfold phiA; rw [M.hF_a, sub_zero, mul_one]
  have hIcc : Icc M.a 1 ∈ 𝓝[>] M.a := Icc_mem_nhdsGT M.ha1
  have hA : ContinuousWithinAt M.A (Icc M.a 1) M.a :=
    (M.A_continuousOn_Iic.mono Icc_subset_Iic_self) M.a ⟨le_rfl, M.ha1.le⟩
  have hF : ContinuousWithinAt M.F (Icc M.a 1) M.a := M.F_continuousOn M.a ⟨le_rfl, M.ha1.le⟩
  have hφ : ContinuousWithinAt (phiA M) (Icc M.a 1) M.a :=
    continuousWithinAt_const.mul (continuousWithinAt_const.sub hF)
  have hid : ContinuousWithinAt (fun w : ℝ => w) (Icc M.a 1) M.a := continuousWithinAt_id
  have hK : ContinuousWithinAt (cutK M ρ) (Icc M.a 1) M.a := by
    unfold cutK
    exact (((continuousWithinAt_const.mul (hφ.pow _)).sub
      ((hid.sub continuousWithinAt_const).mul (hA.pow _))).sub
      (continuousWithinAt_const.mul ((hid.mul (hA.pow _)).sub continuousWithinAt_const))).sub
      (((continuousWithinAt_const.sub hF).div_const _).mul
        ((hid.sub continuousWithinAt_const).mul
          ((continuousWithinAt_const.mul (hA.pow _)).div_const _)))
  have hKa : 0 < cutK M ρ M.a := by
    have hN : M.n - 1 = (M.n - 1 - 1) + 1 := by have := M.hn; omega
    have hcast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
    have h1 : cutK M ρ M.a = (1 - 1 / (M.m : ℝ)) ^ (M.n - 1 - 1) / (M.m : ℝ) ^ 2 *
        (ρ * ((M.m : ℝ) - 1) ^ 2 - ((M.n : ℝ) - 1) * (M.a - ρ)) := by
      unfold cutK
      rw [hφa, hAa, M.hF_a, hcast]
      have hp : (1 - 1 / (M.m : ℝ)) ^ (M.n - 1) =
          (1 - 1 / (M.m : ℝ)) ^ (M.n - 1 - 1) * (1 - 1 / (M.m : ℝ)) := by
        conv_lhs => rw [hN, pow_succ]
      rw [hp]
      generalize (1 - 1 / (M.m : ℝ)) ^ (M.n - 1 - 1) = X
      field_simp
      ring
    rw [h1]
    have := (rhoStar_lt_iff M).mp hρs
    exact mul_pos (by positivity) (by linarith)
  have hle : (M.a - ρ) * M.A M.a ^ (M.n - 1) < M.a * phiA M M.a ^ (M.n - 1) := by
    rw [hAa, hφa]; exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hc _)
  have ev1 : ∀ᶠ w in 𝓝[Icc M.a 1] M.a, 0 < cutK M ρ w := hK.eventually (lt_mem_nhds hKa)
  have ev2 : ∀ᶠ w in 𝓝[Icc M.a 1] M.a,
      (w - ρ) * M.A w ^ (M.n - 1) < M.a * phiA M w ^ (M.n - 1) :=
    ((hid.sub continuousWithinAt_const).mul (hA.pow _)).eventually_lt
      (continuousWithinAt_const.mul (hφ.pow _)) hle
  have hmono : 𝓝[Ioo M.a 1] M.a ≤ 𝓝[Icc M.a 1] M.a := nhdsWithin_mono _ Ioo_subset_Icc_self
  have : (𝓝[Ioo M.a 1] M.a).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT M.ha1]; infer_instance
  obtain ⟨w, hw, hw1, hw2⟩ :=
    (eventually_mem_nhdsWithin.and ((ev1.filter_mono hmono).and (ev2.filter_mono hmono))).exists
  obtain ⟨r₁, h0, hr, hz⟩ := exists_reserve_of_cutoff M hρa hw hw2.le
  have hρ1 := hρa.le.trans M.ha1.le
  refine ⟨r₁, h0, hr, ?_⟩
  have hcut : w = cutoffLt M ρ r₁ := cutoffLt_unique M ρ r₁ hr hρ1
    ⟨max_le (hρa.le.trans hw.1.le) hw.1.le, hw.2.le⟩ hz
  have hSR := prop1_cutoffLt_isSR M ρ r₁ h0 hr hρ1
  rw [← hcut] at hSR
  refine gainsAlways_of_gain (θb := uniformVisit M) hSR (prop1_symmetric M ρ hρ0 _).1 ?_
  have hb := cut_revenue_bound M hρ0 hρa hw h0 hr hz
  have hF0 : 0 < M.F w := by
    rw [← M.hF_a]; exact M.F_strictMonoOn ⟨le_rfl, M.ha1.le⟩ ⟨hw.1.le, hw.2.le⟩ hw.1
  have := mul_pos M.n_pos_real (mul_pos hF0 hw1)
  linarith

/-- For `ρ < ρ*`, a small reserve increase gains in every continuation. -/
theorem prop2_increase {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρs : ρ < M.rhoStar) (hρa : ρ ≤ M.a) :
    ∃ (r : ℝ) (hrρ : ρ ≤ r) (hr1 : r ≤ 1),
      GainsAlways M ρ hρ0 (hρa.trans M.ha1.le) (SPA r (hρ0.trans hrρ) hr1) := by
  obtain ⟨P⟩ := M.exists_inverseDemand
  obtain ⟨t0, ht0, hlt⟩ := increase_gain_of_lt_rhoStar M P hρs
  exact gains_of_increase M P hρ0 hρa ht0.1.le ht0.2.le hlt

/-- **Lemma B.5(i).** With a slack reserve other than `ρ*`, the profile `SPA(ρ)^m` is not an
equilibrium. -/
theorem prop2_i {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ < M.a) (hne : ρ ≠ M.rhoStar) :
    ¬ IsEquilibrium M (spaProfile M ρ hρ0 (hρa.le.trans M.ha1.le)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨_, _, _, hg⟩ := prop2_increase M hρ0 h hρa.le
    exact hg.not_equilibrium
  · obtain ⟨_, _, _, hg⟩ := prop2_cut M hρ0 h hρa
    exact hg.not_equilibrium

/-- A special case of Lemma B.5(ii) (see `proposition2_ii`), with an explicit deviation: a small reserve increase gains at `ρ*`. -/
theorem prop2_ii_increase (ha : 0 < M.a)
    (hneg : ((M.m : ℝ) - 2) * M.rhoStar + ((M.n : ℝ) - 1) * M.psi M.a < 0) :
    ∃ (r : ℝ) (hrρ : M.rhoStar ≤ r) (hr1 : r ≤ 1),
      GainsAlways M M.rhoStar M.rhoStar_nonneg ((M.rhoStar_lt_a ha).le.trans M.ha1.le)
        (SPA r (M.rhoStar_nonneg.trans hrρ) hr1) := by
  have hm := M.m_pos_real
  obtain ⟨P⟩ := M.exists_inverseDemand
  obtain ⟨δ, hδ, h⟩ := theorem2_psi_a_necessary M P hneg
  have hh : 0 < 1 / (M.m : ℝ) := by positivity
  have hmem : 1 / (M.m : ℝ) - min (δ / 2) (1 / (2 * (M.m : ℝ))) ∈
      Ioo (1 / (M.m : ℝ) - δ) (1 / (M.m : ℝ)) := by
    have h1 := min_le_left (δ / 2) (1 / (2 * (M.m : ℝ)))
    have h2 : 0 < min (δ / 2) (1 / (2 * (M.m : ℝ))) := lt_min (by linarith) (by positivity)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h0, hlt⟩ := h _ hmem
  exact gains_of_increase M P M.rhoStar_nonneg (M.rhoStar_lt_a ha).le h0.le hmem.2.le hlt

/-- A special case of Lemma B.5(ii). If `(m-2)ρ* + (n-1)ψ_m(a) < 0`, then `SPA(ρ*)^m` is not an
equilibrium. -/
theorem prop2_ii (ha : 0 < M.a)
    (hneg : ((M.m : ℝ) - 2) * M.rhoStar + ((M.n : ℝ) - 1) * M.psi M.a < 0) :
    ¬ IsEquilibrium M (spaProfile M M.rhoStar M.rhoStar_nonneg
      ((M.rhoStar_lt_a ha).le.trans M.ha1.le)) := by
  obtain ⟨_, _, _, hg⟩ := prop2_ii_increase M ha hneg
  exact hg.not_equilibrium

/-- Corollary 1 for `m = 2` (see `corollary1` for every `m`). In a duopoly with `ψ₂` nondecreasing on `[a,1]`, the profile `SPA(ρ)²` is an
equilibrium if and only if `a > 0`, `ψ₂(a) ≥ 0` and `ρ = ρ*`. -/
theorem corollary1_duopoly (hm2 : M.m = 2) (hpsi : MonotoneOn M.psi (Icc M.a 1)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsEquilibrium M (spaProfile M ρ hρ0 hρ1) ↔
      0 < M.a ∧ 0 ≤ M.psi M.a ∧ ρ = M.rhoStar := by
  constructor
  · intro h
    have hρa : ρ < M.a := by
      by_contra hge
      exact theorem2_not_equilibrium M ρ (not_lt.mp hge) hρ1 h
    have ha : 0 < M.a := hρ0.trans_lt hρa
    have hρ : ρ = M.rhoStar := by
      by_contra hne; exact prop2_i M hρ0 hρa hne h
    subst hρ
    refine ⟨ha, ?_, rfl⟩
    by_contra hneg
    refine prop2_ii M ha ?_ h
    have hm : (M.m : ℝ) = 2 := by exact_mod_cast hm2
    rw [hm, sub_self, zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg M.n_sub_one_pos_real (not_le.mp hneg)
  · rintro ⟨ha, hψ, rfl⟩
    exact (theorem1_covered M ha hpsi hψ).isEquilibrium

end CompetingLotteries

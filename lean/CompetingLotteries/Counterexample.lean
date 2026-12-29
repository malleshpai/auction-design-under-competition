import CompetingLotteries.RandomUnique

/-!
# Proposition 3(ii): the concavity condition cannot be dropped

`exM` is a market with `m = n = 2` and `a = 0`. Its density is `1/10` on `[0, 1/2]`, falls with slope
`-1` until `11/20`, and increases after that. Then `ψ_2` is nondecreasing on `[v*, 1]` and negative
below `v*`, but `p (1 - F(p))` is not concave around `[1/2, 11/20]`, where the density falls fast.

`proposition3_ii`: in this market `SPA(H*)^2` is not an equilibrium, and by Theorem 1(ii) neither is
`SPA(H)^2` for any other `H`.

The profitable deviation is a random reserve. Its distribution equals `H*` below `1/2` and above
`11/20`, and it is constant on `[1/2, 13/25)`. So seller 1 serves values just above `1/2` a little more
often than his rival does, and values just below `13/25` a little less often, and buyers in between
all strictly prefer him. (The proof in the paper pools these buyers instead. Without a pool, revenue
is pinned down by `random_unique`.)
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-! ### The market -/

lemma hasDerivAt_posSq (c x : ℝ) :
    HasDerivAt (fun y => (max (y - c) 0) ^ 2) (2 * max (x - c) 0) x := by
  rcases lt_trichotomy x c with h | h | h
  · rw [max_eq_right (by linarith), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [max_eq_right (by linarith)]; norm_num
  · subst h
    rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (a := fun y => |y - x|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hy
      rw [slope_def_field, sub_self, max_self, Real.norm_eq_abs, abs_div,
        div_le_iff₀ (abs_pos.mpr hne)]
      rcases le_total (y - x) 0 with h | h
      · rw [max_eq_right h]; norm_num; exact mul_self_nonneg _
      · rw [max_eq_left h, abs_of_nonneg h]
        rw [show (y - x) ^ 2 - 0 ^ 2 = (y - x) * (y - x) by ring,
          abs_of_nonneg (mul_self_nonneg _)]
    · have : Tendsto (fun y => |y - x|) (𝓝 x) (𝓝 |x - x|) :=
        ((continuous_id.sub continuous_const).abs).tendsto x
      rw [sub_self, abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  · rw [max_eq_left (by linarith)]
    have h1 : HasDerivAt (fun y => (y - c) ^ 2) (2 * (x - c)) x := by
      have := ((hasDerivAt_id x).sub_const c).pow 2
      refine this.congr_deriv ?_
      simp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_left (by linarith)]

noncomputable def exf (v : ℝ) : ℝ := 1 / 10 - max (v - 1 / 2) 0 + 820 / 81 * max (v - 11 / 20) 0

noncomputable def exF (v : ℝ) : ℝ :=
  v / 10 - (max (v - 1 / 2) 0) ^ 2 / 2 + 410 / 81 * (max (v - 11 / 20) 0) ^ 2

lemma exF_hasDerivAt (v : ℝ) : HasDerivAt exF (exf v) v := by
  have := (((hasDerivAt_id v).div_const 10).sub ((hasDerivAt_posSq (1 / 2) v).div_const 2)).add
    ((hasDerivAt_posSq (11 / 20) v).const_mul (410 / 81))
  refine this.congr_deriv ?_
  unfold exf; ring

lemma exf_continuous : Continuous exf := by unfold exf; fun_prop

lemma exf_low {v : ℝ} (h : v ≤ 1 / 2) : exf v = 1 / 10 := by
  unfold exf; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma exf_mid {v : ℝ} (h1 : 1 / 2 ≤ v) (h2 : v ≤ 11 / 20) : exf v = 3 / 5 - v := by
  unfold exf; rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma exf_high {v : ℝ} (h : 11 / 20 ≤ v) : exf v = 1 / 20 + 739 / 81 * (v - 11 / 20) := by
  unfold exf; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma exF_low {v : ℝ} (h : v ≤ 1 / 2) : exF v = v / 10 := by
  unfold exF; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma exF_mid {v : ℝ} (h1 : 1 / 2 ≤ v) (h2 : v ≤ 11 / 20) :
    exF v = v / 10 - (v - 1 / 2) ^ 2 / 2 := by
  unfold exF; rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma exf_pos (v : ℝ) : 0 < exf v := by
  rcases le_total v (1 / 2) with h | h
  · rw [exf_low h]; norm_num
  rcases le_total v (11 / 20) with h' | h'
  · rw [exf_mid h h']; linarith
  · rw [exf_high h']; nlinarith

/-- The market of Proposition 3(ii). -/
noncomputable def exM : Market where
  m := 2
  n := 2
  hm := le_rfl
  hn := le_rfl
  a := 0
  ha0 := le_rfl
  ha1 := zero_lt_one
  F := fun v => if v ≤ 0 then 0 else exF v
  f := fun v => if v < 0 then 0 else exf v
  hF_a := by simp
  hF_1 := by
    rw [ite_eq_right (by norm_num)]
    unfold exF; rw [max_eq_left (by norm_num), max_eq_left (by norm_num)]; norm_num
  hF_below := fun v hv => ite_eq_left hv
  hf_below := fun v hv => ite_eq_left hv
  hf_cont := exf_continuous.continuousOn.congr fun v hv => ite_eq_right (not_lt.mpr hv.1)
  hf_pos := fun v hv => by rw [ite_eq_right (not_lt.mpr hv.1)]; exact exf_pos v
  hF_deriv_within := fun v hv => by
    rw [ite_eq_right (not_lt.mpr hv.1)]
    refine (exF_hasDerivAt v).hasDerivWithinAt.congr (fun u hu => ?_) ?_
    · split_ifs with h
      · rw [le_antisymm h hu.1, exF_low (by norm_num)]; norm_num
      · rfl
    · split_ifs with h
      · rw [le_antisymm h hv.1, exF_low (by norm_num)]; norm_num
      · rfl
  hF_deriv_open := fun v hv => by
    rw [ite_eq_right (not_lt.mpr hv.1.le)]
    refine (exF_hasDerivAt v).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv.1] with u hu
    exact ite_eq_right (not_le.mpr hu)

lemma exM_a : exM.a = 0 := rfl
lemma exM_m : (exM.m : ℝ) = 2 := by change ((2 : ℕ) : ℝ) = 2; norm_num
lemma exM_n : (exM.n : ℝ) = 2 := by change ((2 : ℕ) : ℝ) = 2; norm_num
lemma exM_n1 : exM.n - 1 = 1 := rfl

lemma exM_f {v : ℝ} (hv : 0 ≤ v) : exM.f v = exf v := ite_eq_right (not_lt.mpr hv)

lemma exM_F {v : ℝ} (hv : 0 ≤ v) : exM.F v = exF v := by
  change (if v ≤ 0 then 0 else exF v) = _
  split_ifs with h
  · rw [le_antisymm h hv, exF_low (by norm_num)]; norm_num
  · rfl

lemma exM_A {v : ℝ} (hv : 0 ≤ v) : exM.A v = (1 + exF v) / 2 := by
  unfold Market.A; rw [exM_F hv, exM_m]; ring

lemma exM_Q {v : ℝ} (hv : 0 ≤ v) : Q exM v = (1 - exF v) / 2 := by
  unfold Q; rw [exM_F hv, exM_m]

lemma exM_psi {v : ℝ} (hv : 0 ≤ v) : exM.psi v = v - (1 - exF v) / (2 * exf v) := by
  unfold Market.psi; rw [exM_F hv, exM_f hv, exM_m]

/-! ### Marginal revenue -/

lemma exM_psi_neg {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 11 / 20) : exM.psi v < 0 := by
  have hf := exf_pos v
  rw [exM_psi h0, sub_neg, lt_div_iff₀ (by linarith)]
  rcases le_total v (1 / 2) with h | h
  · rw [exf_low h, exF_low h]; linarith
  · rw [exf_mid h h1, exF_mid h h1]; nlinarith

lemma exM_psi_mono : MonotoneOn exM.psi (Icc (11 / 20) 1) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := by linarith [hx.1]
  have hy0 : (0 : ℝ) ≤ y := by linarith [hy.1]
  rw [exM_psi hx0, exM_psi hy0]
  have hfx := exf_pos x
  have h1 : exf x ≤ exf y := by rw [exf_high hx.1, exf_high hy.1]; linarith
  have h2 : exF x ≤ exF y := by
    rw [← exM_F hx0, ← exM_F hy0]
    exact exM.F_monotoneOn_Iic (hxy.trans hy.2) hy.2 hxy
  have h3 : exF y ≤ 1 := by rw [← exM_F hy0]; exact (exM.F_mem_Icc_Iic hy.2).2
  have : (1 - exF y) / (2 * exf y) ≤ (1 - exF x) / (2 * exf x) :=
    div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

lemma exM_vStar_gt : 11 / 20 < rrVStar exM := by
  by_contra h
  push Not at h
  exact absurd (psi_nonneg_above exM ⟨h, by norm_num⟩)
    (not_le.mpr (exM_psi_neg (by norm_num) le_rfl))

/-- (P1) and (P2) hold. -/
theorem exM_P1 : MonotoneOn exM.psi (Icc (rrVStar exM) 1) :=
  exM_psi_mono.mono (Icc_subset_Icc_left exM_vStar_gt.le)

theorem exM_P2 : ∀ v ∈ Ico exM.a (rrVStar exM), exM.psi v ≤ 0 := by
  intro v hv
  have h0 : (0 : ℝ) ≤ v := hv.1
  have hv1 := rrVStar_mem_Icc exM
  rcases le_total v (11 / 20) with h | h
  · exact (exM_psi_neg h0 h).le
  · by_contra hcon
    push Not at hcon
    have hv' : v ≤ 1 := hv.2.le.trans hv1.2
    exact absurd (rrVStar_le exM ⟨h0, hv'⟩ fun w hw =>
      hcon.le.trans (exM_psi_mono ⟨h, hv'⟩ ⟨h.trans hw.1, hw.2⟩ hw.1)) (not_le.mpr hv.2)

/-! ### `H*` on `[1/2, 11/20]` -/

/-- The density of `H*`. -/
noncomputable def exh (v : ℝ) : ℝ := HStar exM v * HRate exM v

lemma exH_hasDerivAt {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 11 / 20) :
    HasDerivAt (HStar exM) (exh v) v :=
  HStar_hasDerivAt_above_a exM h0 (h1.trans_lt exM_vStar_gt)

/-- The differential equation. -/
lemma exh_eq {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 11 / 20) :
    v * exh v * exM.A v = HStar exM v * ((1 - exF v) / 2 - v * exf v) := by
  have hA := exM.A_pos (show v ≤ 1 by linarith)
  unfold exh
  rw [HRate_eq exM exM_P2 h0 (h1.trans_lt exM_vStar_gt)]
  unfold HStarRate
  rw [exM_m, exM_n, exM_Q h0.le, exM_f h0.le]
  field_simp

lemma exh_nonneg {v : ℝ} (h0 : 0 < v) : 0 ≤ exh v :=
  mul_nonneg (HStar_pos exM h0).le (HRate_nonneg exM v)

lemma v_exh_le {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : v * exh v ≤ HStar exM v := by
  have h2 := (mul_HRate_le exM h0 h1).2
  rw [exM_n] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (HStar_pos exM h0).le
  unfold exh; linarith

/-- `H*(v) / v` is nonincreasing. -/
lemma exH_ratio {x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) (h1 : y ≤ 11 / 20) :
    HStar exM y * x ≤ HStar exM x * y := by
  have hanti : AntitoneOn (fun v => HStar exM v / v) (Icc x y) := by
    have hpos : ∀ v ∈ Icc x y, 0 < v := fun v hv => h0.trans_le hv.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((HStar_continuous exM).continuousOn.div continuousOn_id fun v hv => (hpos v hv).ne')
      (fun v hv => ?_) fun v hv => ?_
    · rw [interior_Icc] at hv
      have hv0 := hpos v ⟨hv.1.le, hv.2.le⟩
      exact ((exH_hasDerivAt hv0 (hv.2.le.trans h1)).div (hasDerivAt_id v)
        hv0.ne').differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hv
      have hv0 := hpos v ⟨hv.1.le, hv.2.le⟩
      have hd := (exH_hasDerivAt hv0 (hv.2.le.trans h1)).div (hasDerivAt_id v) hv0.ne'
      have e : (fun v => HStar exM v / v) = HStar exM / id := rfl
      rw [e, hd.deriv]
      have := v_exh_le hv0 (by linarith [hv.2] : v ≤ 1)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      simp only [id]; linarith
  have h2 := hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  simp only at h2
  rwa [div_le_div_iff₀ (h0.trans_le hxy) h0] at h2

/-! ### Buyers' visits after the deviation -/

lemma exF_continuous : Continuous exF :=
  continuous_iff_continuousAt.mpr fun v => (exF_hasDerivAt v).continuousAt

lemma exF_strictMono : StrictMono exF :=
  strictMono_of_deriv_pos fun v => by rw [(exF_hasDerivAt v).deriv]; exact exf_pos v

lemma exF_b : exF (1 / 2) = 1 / 20 := by rw [exF_low le_rfl]; norm_num
lemma exF_c : exF (13 / 25) = 259 / 5000 := by
  rw [exF_mid (by norm_num) (by norm_num)]; norm_num
lemma exF_d : exF (11 / 20) = 43 / 800 := by rw [exF_mid (by norm_num) le_rfl]; norm_num
lemma exF_one : exF 1 = 1 := by rw [← exM_F zero_le_one]; exact exM.hF_1

/-- The shift in the distribution of bids from seller 2 to seller 1. -/
noncomputable def exe (v : ℝ) : ℝ :=
  max 0 (min ((exF v - 1 / 20) / 2) (6 / 13 * (43 / 800 - exF v)))

lemma exe_continuous : Continuous exe := by
  have := exF_continuous
  unfold exe; fun_prop

lemma exe_nonneg (v : ℝ) : 0 ≤ exe v := le_max_left _ _

lemma exe_low {v : ℝ} (h : v ≤ 1 / 2) : exe v = 0 := by
  have h1 := exF_strictMono.monotone h
  rw [exF_b] at h1
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

lemma exe_high {v : ℝ} (h : 11 / 20 ≤ v) : exe v = 0 := by
  have h1 := exF_strictMono.monotone h
  rw [exF_d] at h1
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma exe_left {v : ℝ} (h : 1 / 2 ≤ v) (h' : v ≤ 13 / 25) : exe v = (exF v - 1 / 20) / 2 := by
  have h1 := exF_strictMono.monotone h
  have h2 := exF_strictMono.monotone h'
  rw [exF_b] at h1; rw [exF_c] at h2
  unfold exe
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

lemma exe_right {v : ℝ} (h : 13 / 25 ≤ v) (h' : v ≤ 11 / 20) :
    exe v = 6 / 13 * (43 / 800 - exF v) := by
  have h1 := exF_strictMono.monotone h
  have h2 := exF_strictMono.monotone h'
  rw [exF_c] at h1; rw [exF_d] at h2
  unfold exe
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma exe_antitone {x y : ℝ} (hx : 13 / 25 ≤ x) (hxy : x ≤ y) : exe y ≤ exe x := by
  rcases le_total y (11 / 20) with h | h
  · rw [exe_right hx (hxy.trans h), exe_right (hx.trans hxy) h]
    linarith [exF_strictMono.monotone hxy]
  · rw [exe_high h]; exact exe_nonneg x

noncomputable def exA (v : ℝ) : ℝ := (1 + exF v) / 2
noncomputable def exF1 (v : ℝ) : ℝ := exA v + exe v
noncomputable def exF2 (v : ℝ) : ℝ := exA v - exe v

lemma exA_continuous : Continuous exA := by
  have := exF_continuous
  unfold exA; fun_prop
lemma exF1_continuous : Continuous exF1 := exA_continuous.add exe_continuous
lemma exF2_continuous : Continuous exF2 := exA_continuous.sub exe_continuous

lemma exF1_left {v : ℝ} (h : 1 / 2 ≤ v) (h' : v ≤ 13 / 25) : exF1 v = 19 / 40 + exF v := by
  unfold exF1 exA; rw [exe_left h h']; ring

lemma exF2_left {v : ℝ} (h : 1 / 2 ≤ v) (h' : v ≤ 13 / 25) : exF2 v = 21 / 40 := by
  unfold exF2 exA; rw [exe_left h h']; ring

/-- The probability that a buyer visits seller 1. -/
noncomputable def exθ (v : ℝ) : ℝ :=
  if v ∈ Ioc (1 / 2 : ℝ) (13 / 25) then 1 else if v ∈ Ioc (13 / 25 : ℝ) (11 / 20) then 1 / 26
  else 1 / 2

lemma exθ_nonneg (v : ℝ) : 0 ≤ exθ v := by unfold exθ; split_ifs <;> norm_num
lemma exθ_le_one (v : ℝ) : exθ v ≤ 1 := by unfold exθ; split_ifs <;> norm_num
lemma exθ_measurable : Measurable exθ :=
  Measurable.ite measurableSet_Ioc measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

noncomputable def exVisit : VisitStrategy exM where
  θ := fun j => if j = 0 then exθ else fun v => 1 - exθ v
  hmeas := fun j => by
    split_ifs
    · exact exθ_measurable
    · exact measurable_const.sub exθ_measurable
  hnonneg := fun j v => by
    split_ifs
    · exact exθ_nonneg v
    · exact sub_nonneg.mpr (exθ_le_one v)
  hsum := fun v _ => (Fin.sum_univ_two _).trans (show exθ v + (1 - exθ v) = 1 by ring)

lemma exVisit_zero : exVisit.θ 0 = exθ := by
  change (if (0 : Fin exM.m) = 0 then exθ else fun v => 1 - exθ v) = exθ
  exact ite_eq_left rfl

lemma exVisit_ne {j : Fin exM.m} (hj : j ≠ 0) : exVisit.θ j = fun v => 1 - exθ v := by
  change (if j = 0 then exθ else fun v => 1 - exθ v) = _
  exact ite_eq_right hj

/-- Seller 2. -/
def exTwo : Fin exM.m := ⟨1, one_lt_two⟩

lemma exTwo_ne : exTwo ≠ 0 := fun h => one_ne_zero (congrArg Fin.val h)

noncomputable def exHalf : VisitStrategy exM where
  θ := fun _ _ => 1 / 2
  hmeas := fun _ => measurable_const
  hnonneg := fun _ _ => by norm_num
  hsum := fun v _ => by
    change ∑ j : Fin 2, _ = _
    rw [Fin.sum_univ_two]; norm_num

lemma exM_integral_f {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, exM.f t = exF v - exF u := by
  rw [exM.integral_f (huv.trans hv) hv, exM_F hu, exM_F (hu.trans huv)]

lemma effDist_step {θ : VisitStrategy exM} {j : Fin exM.m} {u v c : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) (h : ∀ t ∈ Ioc u v, θ.θ j t = c) :
    effDist exM θ j u = effDist exM θ j v - c * (exF v - exF u) := by
  have h1 := effDist_sub θ j (huv.trans hv) hv
  have h2 : ∫ t in u..v, θ.θ j t * exM.f t = c * (exF v - exF u) := by
    rw [← exM_integral_f hu huv hv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le huv] at ht
    rw [h t ht]
  linarith

lemma effDist_exHalf (j : Fin exM.m) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    effDist exM exHalf j v = exA v := by
  rw [effDist_step (c := 1 / 2) h0 h1 le_rfl fun t _ => rfl, vs_effDist_one, exF_one]
  unfold exA; ring

/-- Bids at a seller visited with probability `1/2 + s (θ_1 - 1/2)`. -/
lemma effDist_exVisit_aux {j : Fin exM.m} {s : ℝ}
    (hs : ∀ v, exVisit.θ j v = 1 / 2 + s * (exθ v - 1 / 2)) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    effDist exM exVisit j v = exA v + s * exe v := by
  have h4 : ∀ v, 11 / 20 ≤ v → v ≤ 1 → effDist exM exVisit j v = exA v := fun v hv hv1 => by
    rw [effDist_step (c := 1 / 2) (by linarith) hv1 le_rfl fun t ht => ?_, vs_effDist_one, exF_one]
    · unfold exA; ring
    · rw [hs]; unfold exθ
      rw [ite_eq_right fun h => by linarith [h.2, ht.1], ite_eq_right fun h => by linarith [h.2, ht.1]]
      ring
  have h3 : ∀ v, 13 / 25 ≤ v → v ≤ 11 / 20 → effDist exM exVisit j v = exA v + s * exe v :=
    fun v hv hv1 => by
      rw [effDist_step (c := 1 / 2 + s * (1 / 26 - 1 / 2)) (by linarith) hv1 (by norm_num)
        fun t ht => ?_, h4 _ le_rfl (by norm_num), exe_right hv hv1]
      · unfold exA; rw [exF_d]; ring
      · rw [hs]; unfold exθ
        rw [ite_eq_right fun h => by linarith [h.2, ht.1], ite_eq_left ⟨by linarith [ht.1], ht.2⟩]
  have h2 : ∀ v, 1 / 2 ≤ v → v ≤ 13 / 25 → effDist exM exVisit j v = exA v + s * exe v :=
    fun v hv hv1 => by
      rw [effDist_step (c := 1 / 2 + s * (1 - 1 / 2)) (by linarith) hv1 (by norm_num)
        fun t ht => ?_, h3 _ le_rfl (by norm_num), exe_left hv hv1, exe_left (by norm_num) le_rfl]
      · unfold exA; rw [exF_c]; ring
      · rw [hs]; unfold exθ
        rw [ite_eq_left ⟨by linarith [ht.1], ht.2⟩]
  rcases le_total v (1 / 2) with h | h
  · rw [effDist_step (c := 1 / 2) h0 h (by norm_num) fun t ht => ?_, h2 _ le_rfl (by norm_num),
      exe_low h, exe_low le_rfl]
    · unfold exA; ring
    · rw [hs]; unfold exθ
      rw [ite_eq_right fun h => by linarith [h.1, ht.2], ite_eq_right fun h => by linarith [h.1, ht.2]]
      ring
  rcases le_total v (13 / 25) with h' | h'
  · exact h2 v h h'
  rcases le_total v (11 / 20) with h'' | h''
  · exact h3 v h' h''
  · rw [h4 v h'' h1, exe_high h'']; ring

lemma effDist_exVisit_zero {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    effDist exM exVisit 0 v = exF1 v := by
  rw [effDist_exVisit_aux (s := 1) (fun v => ?_) h0 h1]
  · unfold exF1; ring
  · rw [exVisit_zero]; ring

lemma effDist_exVisit_ne {j : Fin exM.m} (hj : j ≠ 0) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    effDist exM exVisit j v = exF2 v := by
  rw [effDist_exVisit_aux (s := -1) (fun v => ?_) h0 h1]
  · unfold exF2; ring
  · rw [exVisit_ne hj]; ring

/-! ### The random reserve of the deviation -/

lemma exF1_pos {v : ℝ} (h : 0 ≤ v) : 0 < exF1 v := by
  have h1 := exF_strictMono.monotone h
  rw [exF_low (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
  have h2 := exe_nonneg v
  unfold exF1 exA; linarith

lemma exF2_nonneg {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : 0 ≤ exF2 v := by
  rw [← effDist_exVisit_ne exTwo_ne h0 h1]
  exact effDist_nonneg _ _ h1

/-- Below `11/20` the density of `H*` is large: `v h(v) ≥ (3/2) v H(v)`. -/
lemma exh_ge {v : ℝ} (h0 : 1 / 2 ≤ v) (h1 : v ≤ 13 / 25) : 3 / 2 * HStar exM v ≤ exh v := by
  have hv : 0 < v := by linarith
  have hd := exh_eq hv (by linarith)
  have hH := HStar_pos exM hv
  have hF1 := exF_strictMono.monotone h1
  have hF0 := exF_strictMono.monotone h0
  rw [exF_c] at hF1; rw [exF_b] at hF0
  rw [exM_A hv.le] at hd
  have hf : exf v ≤ 1 / 10 := by rw [exf_mid h0 (by linarith)]; linarith
  have hfp := exf_pos v
  have h2 : 21 / 50 ≤ (1 - exF v) / 2 - v * exf v := by nlinarith
  have h3 : v * ((1 + exF v) / 2) ≤ 7 / 25 := by nlinarith
  have h4 : 0 < v * ((1 + exF v) / 2) := by
    have : 0 < (1 + exF v) / 2 := by linarith
    positivity
  refine le_of_mul_le_mul_right ?_ h4
  calc 3 / 2 * HStar exM v * (v * ((1 + exF v) / 2)) ≤ 3 / 2 * HStar exM v * (7 / 25) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = HStar exM v * (21 / 50) := by ring
    _ ≤ HStar exM v * ((1 - exF v) / 2 - v * exf v) := mul_le_mul_of_nonneg_left h2 hH.le
    _ = exh v * (v * ((1 + exF v) / 2)) := by rw [← hd]; ring

/-- `H*/F_1` is nondecreasing on `[1/2, 13/25]`. -/
lemma exH_div_mono : MonotoneOn (fun v => HStar exM v / (19 / 40 + exF v)) (Icc (1 / 2) (13 / 25)) := by
  have hpos : ∀ v ∈ Icc (1 / 2 : ℝ) (13 / 25), 21 / 40 ≤ 19 / 40 + exF v := fun v hv => by
    have := exF_strictMono.monotone hv.1
    rw [exF_b] at this; linarith
  have hd : ∀ v ∈ Icc (1 / 2 : ℝ) (13 / 25), HasDerivAt (fun v => HStar exM v / (19 / 40 + exF v))
      ((exh v * (19 / 40 + exF v) - HStar exM v * exf v) / (19 / 40 + exF v) ^ 2) v := fun v hv =>
    (exH_hasDerivAt (by linarith [hv.1]) (by linarith [hv.2])).div
      ((exF_hasDerivAt v).const_add _) (by linarith [hpos v hv])
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt) fun v hv => ?_
  have hv := interior_subset hv
  rw [(hd v hv).deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  have h1 := exh_ge hv.1 hv.2
  have h2 := hpos v hv
  have hH := HStar_pos exM (show 0 < v by linarith [hv.1])
  have hf : exf v ≤ 1 / 10 := by rw [exf_mid hv.1 (by linarith [hv.2])]; linarith [hv.1]
  nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith), mul_le_mul_of_nonneg_left hf hH.le]

/-- The probability of a reserve below `1/2` in the deviation, which has no reserves in
`(1/2, 13/25)`. -/
noncomputable def exhb : ℝ :=
  21 / 40 * (∫ v in (1 / 2 : ℝ)..13 / 25, HStar exM v) / ∫ v in (1 / 2 : ℝ)..13 / 25, (19 / 40 + exF v)

lemma exF1int_pos : 0 < ∫ v in (1 / 2 : ℝ)..13 / 25, (19 / 40 + exF v) := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_const.add exF_continuous).intervalIntegrable _ _) (fun v hv => ?_) (by norm_num)
  have := exF_strictMono.monotone hv.1.le
  rw [exF_b] at this; linarith

lemma exhb_eq : exhb * ∫ v in (1 / 2 : ℝ)..13 / 25, (19 / 40 + exF v) =
    21 / 40 * ∫ v in (1 / 2 : ℝ)..13 / 25, HStar exM v := by
  unfold exhb; rw [div_mul_cancel₀ _ exF1int_pos.ne']

lemma exhb_ge : HStar exM (1 / 2) ≤ exhb := by
  unfold exhb
  rw [le_div_iff₀ exF1int_pos, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul (continuous_const.add exF_continuous)).intervalIntegrable _ _)
    ((continuous_const.mul (HStar_continuous exM)).intervalIntegrable _ _) fun v hv => ?_
  have h := exH_div_mono ⟨le_rfl, by norm_num⟩ hv hv.1
  have hp := exF_strictMono.monotone hv.1
  simp only at h
  rw [exF_b] at h hp
  rw [div_le_div_iff₀ (by norm_num) (by linarith)] at h
  linarith

lemma exhb_le : exhb ≤ HStar exM (13 / 25) * (21 / 40) / (19 / 40 + exF (13 / 25)) := by
  have hc : 0 < 19 / 40 + exF (13 / 25) := by rw [exF_c]; norm_num
  unfold exhb
  rw [div_le_iff₀ exF1int_pos, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul (HStar_continuous exM)).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_const.add exF_continuous)).intervalIntegrable _ _)
    fun v hv => ?_
  have h := exH_div_mono hv ⟨by norm_num, le_rfl⟩ hv.2
  have hp := exF_strictMono.monotone hv.1
  simp only at h
  rw [exF_b] at hp
  rw [div_le_iff₀ (by linarith)] at h
  calc 21 / 40 * HStar exM v ≤ 21 / 40 * (HStar exM (13 / 25) / (19 / 40 + exF (13 / 25)) *
        (19 / 40 + exF v)) := by linarith
    _ = _ := by ring

lemma exhb_le' : exhb ≤ 26 / 25 * HStar exM (1 / 2) := by
  have h1 := exhb_le
  have h2 := exH_ratio (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 13 / 25)
    (by norm_num)
  have hH := HStar_pos exM (show (0 : ℝ) < 13 / 25 by norm_num)
  rw [exF_c, div_eq_mul_inv, show HStar exM (13 / 25) * (21 / 40) * (19 / 40 + 259 / 5000)⁻¹ =
    HStar exM (13 / 25) * (2625 / 2634) by norm_num [mul_assoc]] at h1
  linarith

/-- The distribution of reserves of the deviation. -/
noncomputable def exG (v : ℝ) : ℝ :=
  if v < 1 / 2 then HStar exM v else if v < 13 / 25 then exhb else HStar exM v * exF2 v / exF1 v

lemma exG_low {v : ℝ} (h : v < 1 / 2) : exG v = HStar exM v := ite_eq_left h
lemma exG_mid {v : ℝ} (h : 1 / 2 ≤ v) (h' : v < 13 / 25) : exG v = exhb := by
  unfold exG; rw [ite_eq_right (not_lt.mpr h), ite_eq_left h']
lemma exG_high {v : ℝ} (h : 13 / 25 ≤ v) : exG v = HStar exM v * exF2 v / exF1 v := by
  unfold exG; rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr h)]

lemma exG_mono_high {x y : ℝ} (hx : 13 / 25 ≤ x) (hxy : x ≤ y) :
    HStar exM x * exF2 x / exF1 x ≤ HStar exM y * exF2 y / exF1 y := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := exF1_pos hx0
  have h2 := exF1_pos (hx0.trans hxy)
  have hH := HStar_mono exM hxy
  have hH0 := HStar_nonneg exM x
  have hA : exA x ≤ exA y := by unfold exA; linarith [exF_strictMono.monotone hxy]
  have hA0 : 0 < exA x := by
    have := exF_strictMono.monotone hx
    rw [exF_c] at this; unfold exA; linarith
  have he := exe_antitone hx hxy
  have hey := exe_nonneg y
  have hq : exF2 x / exF1 x ≤ exF2 y / exF1 y := by
    rw [div_le_div_iff₀ h1 h2]
    unfold exF1 exF2
    nlinarith [mul_le_mul hA he hey (hA0.le.trans hA)]
  have h2y : 0 ≤ exF2 y := by
    rcases le_total y 1 with h | h
    · exact exF2_nonneg (hx0.trans hxy) h
    · unfold exF2; rw [exe_high (by linarith)]; linarith
  rw [mul_div_assoc, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hq hH0).trans
    (mul_le_mul_of_nonneg_right hH (div_nonneg h2y h2.le))

lemma exG_monotone : Monotone exG := by
  have hhi : ∀ y, 13 / 25 ≤ y → exhb ≤ HStar exM y * exF2 y / exF1 y := fun y hy => by
    refine le_trans ?_ (exG_mono_high le_rfl hy)
    rw [exF2_left (by norm_num) le_rfl, exF1_left (by norm_num) le_rfl]
    exact exhb_le
  have hlo : ∀ x, x < 1 / 2 → HStar exM x ≤ exhb := fun x hx =>
    (HStar_mono exM hx.le).trans exhb_ge
  intro x y hxy
  rcases lt_or_ge x (1 / 2) with hx | hx
  · rw [exG_low hx]
    rcases lt_or_ge y (1 / 2) with hy | hy
    · rw [exG_low hy]; exact HStar_mono exM hxy
    rcases lt_or_ge y (13 / 25) with hy' | hy'
    · rw [exG_mid hy hy']; exact hlo x hx
    · rw [exG_high hy']; exact (hlo x hx).trans (hhi y hy')
  rcases lt_or_ge x (13 / 25) with hx' | hx'
  · rw [exG_mid hx hx']
    rcases lt_or_ge y (13 / 25) with hy' | hy'
    · rw [exG_mid (hx.trans hxy) hy']
    · rw [exG_high hy']; exact hhi y hy'
  · rw [exG_high hx', exG_high (hx'.trans hxy)]; exact exG_mono_high hx' hxy

lemma exG_right (v : ℝ) : ContinuousWithinAt exG (Ici v) v := by
  rcases lt_or_ge v (1 / 2) with h | h
  · refine ((HStar_continuous exM).continuousAt.congr ?_).continuousWithinAt
    filter_upwards [gt_mem_nhds h] with u hu using (exG_low hu).symm
  rcases lt_or_ge v (13 / 25) with h' | h'
  · refine (continuousWithinAt_const (b := exhb)).congr_of_eventuallyEq ?_ (exG_mid h h')
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h')] with u hu hu'
    exact exG_mid (h.trans hu) hu'
  · refine ContinuousWithinAt.congr (f := fun u => HStar exM u * exF2 u / exF1 u) ?_
      (fun u hu => exG_high (h'.trans hu)) (exG_high h')
    exact ((((HStar_continuous exM).mul exF2_continuous).continuousAt).div
      exF1_continuous.continuousAt (exF1_pos (by linarith)).ne').continuousWithinAt

lemma exists_exκ : ∃ κ : ProbabilityMeasure (Icc (0 : ℝ) 1), resCDF κ = exG := by
  refine exists_resCDF exG_monotone exG_right (fun v hv => ?_) fun v hv => ?_
  · rw [exG_low (by linarith), HStar_of_le_zero exM hv.le]
  · have h1 := exF1_pos (show 0 ≤ v by linarith)
    rw [exG_high (by linarith),
      HStar_of_rrVStar_le exM ((rrVStar_mem_Icc exM).2.trans hv)]
    unfold exF1 exF2 at *
    rw [exe_high (by linarith)] at *
    rw [sub_zero, add_zero, one_mul, div_self (by linarith)]

/-! ### Surplus after the deviation -/

lemma integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable f volume a b ∧ ∫ x in a..b, f x = ∫ x in a..b, g x := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((hg.intervalIntegrable a b).1.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun x hx => (h x hx).symm) measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h

/-- Surplus on the path of play. -/
noncomputable def exS0 (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, HStar exM u * exA u
/-- Surplus at seller 2 after the deviation. -/
noncomputable def exS2 (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, HStar exM u * exF2 u
/-- Surplus at seller 1 after the deviation. -/
noncomputable def exS1 (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, exG u * exF1 u
/-- The advantage of seller 1 on `[1/2, 13/25]`. -/
noncomputable def exσ (v : ℝ) : ℝ :=
  ∫ u in (1 / 2 : ℝ)..v, (exhb * (19 / 40 + exF u) - 21 / 40 * HStar exM u)

lemma exσ_integrand_continuous :
    Continuous fun u => exhb * (19 / 40 + exF u) - 21 / 40 * HStar exM u :=
  (continuous_const.mul (continuous_const.add exF_continuous)).sub
    (continuous_const.mul (HStar_continuous exM))

lemma exS0_hasDerivAt (v : ℝ) : HasDerivAt exS0 (HStar exM v * exA v) v :=
  (((HStar_continuous exM).mul exA_continuous).integral_hasStrictDerivAt 0 v).hasDerivAt
lemma exS2_hasDerivAt (v : ℝ) : HasDerivAt exS2 (HStar exM v * exF2 v) v :=
  (((HStar_continuous exM).mul exF2_continuous).integral_hasStrictDerivAt 0 v).hasDerivAt
lemma exσ_hasDerivAt (v : ℝ) :
    HasDerivAt exσ (exhb * (19 / 40 + exF v) - 21 / 40 * HStar exM v) v :=
  (exσ_integrand_continuous.integral_hasStrictDerivAt _ v).hasDerivAt

lemma exS0_continuous : Continuous exS0 :=
  continuous_iff_continuousAt.mpr fun v => (exS0_hasDerivAt v).continuousAt
lemma exS2_continuous : Continuous exS2 :=
  continuous_iff_continuousAt.mpr fun v => (exS2_hasDerivAt v).continuousAt
lemma exσ_continuous : Continuous exσ :=
  continuous_iff_continuousAt.mpr fun v => (exσ_hasDerivAt v).continuousAt

lemma exσ_b : exσ (1 / 2) = 0 := intervalIntegral.integral_same

lemma exσ_c : exσ (13 / 25) = 0 := by
  have h : exσ (13 / 25) = (∫ u in (1 / 2 : ℝ)..13 / 25, exhb * (19 / 40 + exF u)) -
      ∫ u in (1 / 2 : ℝ)..13 / 25, 21 / 40 * HStar exM u :=
    intervalIntegral.integral_sub
      ((continuous_const.mul (continuous_const.add exF_continuous)).intervalIntegrable _ _)
      ((continuous_const.mul (HStar_continuous exM)).intervalIntegrable _ _)
  rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, exhb_eq, sub_self]

/-- Seller 1 is strictly better inside `(1/2, 13/25)`. -/
lemma exσ_ge {v : ℝ} (h0 : 1 / 2 ≤ v) (h1 : v ≤ 13 / 25) :
    HStar exM (1 / 2) / 4 * ((v - 1 / 2) * (13 / 25 - v)) ≤ exσ v := by
  set s := HStar exM (1 / 2) with hs
  let g : ℝ → ℝ := fun v => exσ v - s / 4 * ((v - 1 / 2) * (13 / 25 - v))
  let g' : ℝ → ℝ := fun v => exhb * (19 / 40 + exF v) - 21 / 40 * HStar exM v
    - s / 4 * (51 / 50 - 2 * v)
  have hg : ∀ v, HasDerivAt g (g' v) v := fun v => by
    have := (exσ_hasDerivAt v).sub ((((hasDerivAt_id v).sub_const (1 / 2)).mul
      ((hasDerivAt_id v).const_sub (13 / 25))).const_mul (s / 4))
    refine this.congr_deriv ?_
    simp only [id, g']; ring
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun v => (hg v).continuousAt
  have hg'' : ∀ v ∈ Icc (1 / 2 : ℝ) (13 / 25), HasDerivAt g'
      (exhb * exf v - 21 / 40 * exh v + s / 2) v := fun v hv => by
    have := ((((exF_hasDerivAt v).const_add (19 / 40)).const_mul exhb).sub
      ((exH_hasDerivAt (by linarith [hv.1]) (by linarith [hv.2])).const_mul (21 / 40))).sub
      ((((hasDerivAt_id v).const_mul 2).const_sub (51 / 50)).const_mul (s / 4))
    refine this.congr_deriv ?_
    ring
  have hanti : AntitoneOn g' (Icc (1 / 2) (13 / 25)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun v hv => (hg'' v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hg'' v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      fun v hv => ?_
    have hv := interior_subset hv
    rw [(hg'' v hv).deriv]
    have h2 := exh_ge hv.1 hv.2
    have h3 := HStar_mono exM hv.1
    have h4 := exhb_le'
    have hf : exf v ≤ 1 / 10 := by rw [exf_mid hv.1 (by linarith [hv.2])]; linarith [hv.1]
    have hs0 : 0 < s := HStar_pos exM (by norm_num)
    have hb0 : 0 ≤ exhb := hs0.le.trans exhb_ge
    have h5 := mul_le_mul_of_nonneg_left hf hb0
    linarith
  have hconc : ConcaveOn ℝ (Icc (1 / 2) (13 / 25)) g := by
    have hd : deriv g = g' := funext fun v => (hg v).deriv
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hgc.continuousOn
      (fun v _ => (hg v).differentiableAt.differentiableWithinAt) ?_
    rw [hd]; exact hanti.mono interior_subset
  have hgb : g (1 / 2) = 0 := by simp only [g]; rw [exσ_b]; ring
  have hgc' : g (13 / 25) = 0 := by simp only [g]; rw [exσ_c]; ring
  have h := hconc.min_le_of_mem_Icc (x := 1 / 2) (y := 13 / 25) ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, le_rfl⟩ ⟨h0, h1⟩
  rw [hgb, hgc', min_self] at h
  simp only [g] at h
  linarith

lemma exσ_nonneg {v : ℝ} (h0 : 1 / 2 ≤ v) (h1 : v ≤ 13 / 25) : 0 ≤ exσ v :=
  le_trans (mul_nonneg (by linarith [HStar_pos exM (show (0 : ℝ) < 1 / 2 by norm_num)])
    (mul_nonneg (by linarith) (by linarith))) (exσ_ge h0 h1)

lemma exG_mul_low {v : ℝ} (h : v < 1 / 2) : exG v * exF1 v = HStar exM v * exF2 v := by
  rw [exG_low h]; unfold exF1 exF2; rw [exe_low h.le, add_zero, sub_zero]

lemma exG_mul_high {v : ℝ} (h : 13 / 25 ≤ v) : exG v * exF1 v = HStar exM v * exF2 v := by
  rw [exG_high h, div_mul_cancel₀ _ (exF1_pos (by linarith)).ne']

lemma exG_mul_mid {v : ℝ} (h : 1 / 2 ≤ v) (h' : v < 13 / 25) :
    exG v * exF1 v = HStar exM v * exF2 v + (exhb * (19 / 40 + exF v) - 21 / 40 * HStar exM v) := by
  rw [exG_mid h h', exF1_left h h'.le, exF2_left h h'.le]; ring

lemma exHF2_continuous : Continuous fun v => HStar exM v * exF2 v :=
  (HStar_continuous exM).mul exF2_continuous

lemma exS1_low {v : ℝ} (h0 : 0 ≤ v) (h : v ≤ 1 / 2) :
    IntervalIntegrable (fun u => exG u * exF1 u) volume 0 v ∧ exS1 v = exS2 v :=
  integral_congr_Ioo h0 exHF2_continuous fun _ hu => exG_mul_low (hu.2.trans_le h)

lemma exS1_mid {v : ℝ} (h0 : 1 / 2 ≤ v) (h : v ≤ 13 / 25) :
    IntervalIntegrable (fun u => exG u * exF1 u) volume 0 v ∧ exS1 v = exS2 v + exσ v := by
  have h1 := exS1_low (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
  have h2 := integral_congr_Ioo (f := fun u => exG u * exF1 u) h0
    (exHF2_continuous.add exσ_integrand_continuous)
    fun u hu => exG_mul_mid hu.1.le (hu.2.trans_le h)
  refine ⟨h1.1.trans h2.1, ?_⟩
  have h3 : exS1 v = exS1 (1 / 2) + ∫ u in (1 / 2 : ℝ)..v, exG u * exF1 u :=
    (intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1).symm
  have h4 : exS2 v = exS2 (1 / 2) + ∫ u in (1 / 2 : ℝ)..v, HStar exM u * exF2 u :=
    (intervalIntegral.integral_add_adjacent_intervals (exHF2_continuous.intervalIntegrable _ _)
      (exHF2_continuous.intervalIntegrable _ _)).symm
  have h5 : ∫ u in (1 / 2 : ℝ)..v, exG u * exF1 u =
      (∫ u in (1 / 2 : ℝ)..v, HStar exM u * exF2 u) + exσ v :=
    h2.2.trans (intervalIntegral.integral_add (exHF2_continuous.intervalIntegrable _ _)
      (exσ_integrand_continuous.intervalIntegrable _ _))
  rw [h3, h1.2, h5, h4]; ring

lemma exS1_high {v : ℝ} (h0 : 13 / 25 ≤ v) : exS1 v = exS2 v := by
  have h1 := exS1_mid (by norm_num : (1 / 2 : ℝ) ≤ 13 / 25) le_rfl
  have h2 := integral_congr_Ioo (f := fun u => exG u * exF1 u) h0 exHF2_continuous
    fun u hu => exG_mul_high hu.1.le
  have h3 : exS1 v = exS1 (13 / 25) + ∫ u in (13 / 25 : ℝ)..v, exG u * exF1 u :=
    (intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1).symm
  have h4 : exS2 v = exS2 (13 / 25) + ∫ u in (13 / 25 : ℝ)..v, HStar exM u * exF2 u :=
    (intervalIntegral.integral_add_adjacent_intervals (exHF2_continuous.intervalIntegrable _ _)
      (exHF2_continuous.intervalIntegrable _ _)).symm
  rw [h3, h1.2, h2.2, h4, exσ_c]; ring

/-! ### Revenue -/

/-- The part of the gain that is a total derivative, for a shift `e` in the distribution of bids. -/
noncomputable def exK (e : ℝ → ℝ) (v : ℝ) : ℝ :=
  (v * HStar exM v * exA v - exS0 v) * e v - v * HStar exM v * e v ^ 2 / 2 +
    (exS0 v - exS2 v) * e v - (exS0 v - exS2 v) * ((1 - exF v) / 2)

lemma exA_hasDerivAt (v : ℝ) : HasDerivAt exA (exf v / 2) v :=
  ((exF_hasDerivAt v).const_add 1).div_const 2

/-- The differential equation for `H*` makes the first-order effect of a shift vanish. -/
lemma exK_hasDerivAt {e : ℝ → ℝ} {e' v : ℝ} (h0 : 0 < v) (h1 : v ≤ 11 / 20)
    (he : HasDerivAt e e' v) (hee : exe v = e v) :
    HasDerivAt (exK e) ((v * HStar exM v * exF2 v - exS2 v) * (exf v / 2 + e')
      - (v * HStar exM v * exA v - exS0 v) * (exf v / 2)
      + (HStar exM v - v * exh v) * e v ^ 2 / 2) v := by
  have hH := exH_hasDerivAt h0 h1
  have hode := exh_eq h0 h1
  rw [exM_A h0.le] at hode
  have hvH := (hasDerivAt_id v).mul hH
  have hE := (exS0_hasDerivAt v).sub (exS2_hasDerivAt v)
  have hQ := ((exF_hasDerivAt v).const_sub 1).div_const 2
  have hd := (((((hvH.mul (exA_hasDerivAt v)).sub (exS0_hasDerivAt v)).mul he).sub
    ((hvH.mul (he.pow 2)).div_const 2)).add (hE.mul he)).sub (hE.mul hQ)
  refine hd.congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, exF2, hee]
  unfold exA
  linear_combination (e v) * hode

/-- A buyer's contribution to seller 1's revenue on the path. -/
noncomputable def exJ (v : ℝ) : ℝ := (v * HStar exM v * exA v - exS0 v) * (exf v / 2)

lemma exJ_continuous : Continuous exJ :=
  (((continuous_id.mul (HStar_continuous exM)).mul exA_continuous).sub exS0_continuous).mul
    (exf_continuous.div_const 2)

/-- The second-order loss from shifting buyers is small. -/
lemma ex_loss {v : ℝ} (h0 : 1 / 2 ≤ v) (h1 : v ≤ 11 / 20) :
    (HStar exM v - v * exh v) * exe v ^ 2 / 2 ≤ HStar exM (1 / 2) * (891 / 2000000000) := by
  have hv : 0 < v := by linarith
  have h2 := exH_ratio (by norm_num : (0 : ℝ) < 1 / 2) h0 h1
  have hb := HStar_pos exM (show (0 : ℝ) < 1 / 2 by norm_num)
  have hH : HStar exM v ≤ 11 / 10 * HStar exM (1 / 2) := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    linarith
  have hh : 0 ≤ v * exh v := mul_nonneg hv.le (exh_nonneg hv)
  have he0 := exe_nonneg v
  have he : exe v ≤ 9 / 10000 := by
    rcases le_total v (13 / 25) with h | h
    · rw [exe_left h0 h]
      have := exF_strictMono.monotone h
      rw [exF_c] at this; linarith
    · have := exe_antitone le_rfl h
      rw [exe_right le_rfl (by norm_num), exF_c] at this
      linarith
  have he2 : exe v ^ 2 ≤ 81 / 100000000 := by nlinarith
  calc (HStar exM v - v * exh v) * exe v ^ 2 / 2 ≤ 11 / 10 * HStar exM (1 / 2) * exe v ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right
          (show HStar exM v - v * exh v ≤ 11 / 10 * HStar exM (1 / 2) by linarith) (sq_nonneg (exe v))
        linarith
    _ ≤ 11 / 10 * HStar exM (1 / 2) * (81 / 100000000) / 2 := by
        have := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 11 / 10 * HStar exM (1 / 2) by linarith)
        linarith
    _ = _ := by ring

/-- Revenue on `[1/2, 13/25]`, where all buyers visit seller 1. -/
noncomputable def exR2 (v : ℝ) : ℝ :=
  (v * (HStar exM v * exF2 v + (exhb * (19 / 40 + exF v) - 21 / 40 * HStar exM v))
    - (exS2 v + exσ v)) * exf v
/-- Revenue above `13/25` when a share `c` of buyers visits seller 1. -/
noncomputable def exR3 (c v : ℝ) : ℝ := (v * (HStar exM v * exF2 v) - exS2 v) * (c * exf v)

lemma exR2_continuous : Continuous exR2 :=
  ((continuous_id.mul (exHF2_continuous.add exσ_integrand_continuous)).sub
    (exS2_continuous.add exσ_continuous)).mul exf_continuous
lemma exR3_continuous (c : ℝ) : Continuous (exR3 c) :=
  ((continuous_id.mul exHF2_continuous).sub exS2_continuous).mul
    (continuous_const.mul exf_continuous)

noncomputable def exe1 (v : ℝ) : ℝ := (exF v - 1 / 20) / 2
noncomputable def exe2 (v : ℝ) : ℝ := 6 / 13 * (43 / 800 - exF v)

lemma exe1_hasDerivAt (v : ℝ) : HasDerivAt exe1 (exf v / 2) v :=
  ((exF_hasDerivAt v).sub_const _).div_const 2
lemma exe2_hasDerivAt (v : ℝ) : HasDerivAt exe2 (6 / 13 * -exf v) v :=
  ((exF_hasDerivAt v).const_sub _).const_mul _

lemma exK_continuous {e : ℝ → ℝ} (he : Continuous e) : Continuous (exK e) := by
  have h1 := HStar_continuous exM
  have h2 := exA_continuous
  have h3 := exS0_continuous
  have h4 := exS2_continuous
  have h5 := exF_continuous
  unfold exK; fun_prop

lemma exe1_continuous : Continuous exe1 := (exF_continuous.sub continuous_const).div_const 2
lemma exe2_continuous : Continuous exe2 := continuous_const.mul (continuous_const.sub exF_continuous)

/-- The gain on `[1/2, 13/25]`. -/
lemma ex_gain_left : exK exe1 (13 / 25) - exK exe1 (1 / 2) + HStar exM (1 / 2) * (9 / 100000000) ≤
    ∫ v in (1 / 2 : ℝ)..13 / 25, (exR2 v - exJ v) := by
  set s := HStar exM (1 / 2) with hs
  have hs0 : 0 < s := HStar_pos exM (by norm_num)
  let L : ℝ → ℝ := fun v => exK exe1 v + v * (3 / 5 - v) * exσ v +
    (3 / 40 * s * (-v ^ 3 / 3 + 51 / 100 * v ^ 2 - 13 / 50 * v) - s * (891 / 2000000000) * v)
  have hL := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := L)
    (φ := fun v => exR2 v - exJ v) (a := 1 / 2) (b := 13 / 25) (by norm_num)
    (g' := fun v => ((v * HStar exM v * exF2 v - exS2 v) * (exf v / 2 + exf v / 2)
      - (v * HStar exM v * exA v - exS0 v) * (exf v / 2)
      + (HStar exM v - v * exh v) * exe1 v ^ 2 / 2) + ((3 / 5 - 2 * v) * exσ v +
      v * (3 / 5 - v) * (exhb * (19 / 40 + exF v) - 21 / 40 * HStar exM v)) +
      (3 / 40 * s * ((v - 1 / 2) * (13 / 25 - v)) - s * (891 / 2000000000)))
    (by
      have h1 := exK_continuous exe1_continuous
      have h2 := exσ_continuous
      exact Continuous.continuousOn (by simp only [L]; fun_prop))
    (fun v hv => by
      have h0 : 0 < v := by linarith [hv.1]
      have h1 := exK_hasDerivAt h0 (by linarith [hv.2]) (exe1_hasDerivAt v)
        (exe_left hv.1.le hv.2.le)
      have h2 := ((hasDerivAt_id v).mul ((hasDerivAt_id v).const_sub (3 / 5))).mul
        (exσ_hasDerivAt v)
      have h3 := (((((hasDerivAt_id v).pow 3).neg.div_const 3).add
        (((hasDerivAt_id v).pow 2).const_mul (51 / 100))).sub
        ((hasDerivAt_id v).const_mul (13 / 50))).const_mul (3 / 40 * s)
      have h4 := (hasDerivAt_id v).const_mul (s * (891 / 2000000000))
      refine HasDerivAt.hasDerivWithinAt (((h1.add h2).add (h3.sub h4)).congr_deriv ?_)
      simp only [id, Pi.mul_apply]
      norm_num
      ring)
    ((exR2_continuous.sub exJ_continuous).continuousOn.integrableOn_Icc)
    (fun v hv => by
      have h1 := ex_loss hv.1.le (by linarith [hv.2])
      rw [exe_left hv.1.le hv.2.le] at h1
      have h2 := exσ_ge hv.1.le hv.2.le
      have h3 := exσ_nonneg hv.1.le hv.2.le
      have h4 : 3 / 10 * exσ v ≤ (3 * v - 6 / 5) * exσ v :=
        mul_le_mul_of_nonneg_right (by linarith [hv.1]) h3
      have hf : exf v = 3 / 5 - v := exf_mid hv.1.le (by linarith [hv.2])
      simp only [exR2, exJ, exe1]
      rw [hf]
      rw [← hs] at h1 h2
      linarith)
  simp only [L] at hL
  rw [exσ_b, exσ_c] at hL
  linarith

/-- The gain on `[13/25, 11/20]`. -/
lemma ex_gain_right : exK exe2 (11 / 20) - exK exe2 (13 / 25) - HStar exM (1 / 2) *
    (3 / 200000000) ≤ ∫ v in (13 / 25 : ℝ)..11 / 20, (exR3 (1 / 26) v - exJ v) := by
  set s := HStar exM (1 / 2) with hs
  have hs0 : 0 < s := HStar_pos exM (by norm_num)
  let L : ℝ → ℝ := fun v => exK exe2 v - s * (891 / 2000000000) * v
  have hL := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := L)
    (φ := fun v => exR3 (1 / 26) v - exJ v) (a := 13 / 25) (b := 11 / 20) (by norm_num)
    (g' := fun v => ((v * HStar exM v * exF2 v - exS2 v) * (exf v / 2 + 6 / 13 * -exf v)
      - (v * HStar exM v * exA v - exS0 v) * (exf v / 2)
      + (HStar exM v - v * exh v) * exe2 v ^ 2 / 2) - s * (891 / 2000000000))
    (by
      have h1 := exK_continuous exe2_continuous
      exact Continuous.continuousOn (by simp only [L]; fun_prop))
    (fun v hv => by
      have h0 : 0 < v := by linarith [hv.1]
      have h1 := exK_hasDerivAt h0 hv.2.le (exe2_hasDerivAt v) (exe_right hv.1.le hv.2.le)
      have h4 := (hasDerivAt_id v).const_mul (s * (891 / 2000000000))
      refine HasDerivAt.hasDerivWithinAt ((h1.sub h4).congr_deriv ?_)
      ring)
    (((exR3_continuous _).sub exJ_continuous).continuousOn.integrableOn_Icc)
    (fun v hv => by
      have h1 := ex_loss (by linarith [hv.1]) hv.2.le
      rw [exe_right hv.1.le hv.2.le] at h1
      simp only [exR3, exJ, exe2]
      rw [← hs] at h1
      linarith)
  simp only [L] at hL
  linarith

lemma exS_eq_b : exS0 (1 / 2) = exS2 (1 / 2) :=
  (integral_congr_Ioo (by norm_num) exHF2_continuous fun u hu => by
    unfold exF2; rw [exe_low hu.2.le, sub_zero]).2

lemma exS_diff {v : ℝ} (h : 11 / 20 ≤ v) :
    exS0 v - exS2 v = exS0 (11 / 20) - exS2 (11 / 20) := by
  have hc := (HStar_continuous exM).mul exA_continuous
  have h1 : exS0 v = exS0 (11 / 20) + ∫ u in (11 / 20 : ℝ)..v, HStar exM u * exA u :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have h2 : exS2 v = exS2 (11 / 20) + ∫ u in (11 / 20 : ℝ)..v, HStar exM u * exF2 u :=
    (intervalIntegral.integral_add_adjacent_intervals (exHF2_continuous.intervalIntegrable _ _)
      (exHF2_continuous.intervalIntegrable _ _)).symm
  have h3 : ∫ u in (11 / 20 : ℝ)..v, HStar exM u * exA u =
      ∫ u in (11 / 20 : ℝ)..v, HStar exM u * exF2 u :=
    (integral_congr_Ioo h exHF2_continuous fun u hu => by
      unfold exF2; rw [exe_high hu.1.le, sub_zero]).2
  rw [h1, h2, h3]; ring

/-- Above `11/20` all types pay less surplus to seller 1. -/
lemma ex_gain_top : ∫ v in (11 / 20 : ℝ)..1, (exR3 (1 / 2) v - exJ v) =
    (exS0 (11 / 20) - exS2 (11 / 20)) * ((1 - exF (11 / 20)) / 2) := by
  have h : ∀ v ∈ Ioo (11 / 20 : ℝ) 1, exR3 (1 / 2) v - exJ v =
      (exS0 (11 / 20) - exS2 (11 / 20)) / 2 * exf v := fun v hv => by
    rw [← exS_diff hv.1.le]
    unfold exR3 exJ exF2
    rw [exe_high hv.1.le]; ring
  have hc : Continuous fun v => (exS0 (11 / 20) - exS2 (11 / 20)) / 2 * exf v :=
    continuous_const.mul exf_continuous
  rw [(integral_congr_Ioo (by norm_num) hc h).2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => exF_hasDerivAt v)
      (exf_continuous.intervalIntegrable _ _), exF_one]
  ring

/-- The deviation pays. -/
lemma ex_gain : ∫ v in (0 : ℝ)..1, exJ v < (∫ v in (0 : ℝ)..1 / 2, exJ v) +
    (∫ v in (1 / 2 : ℝ)..13 / 25, exR2 v) + (∫ v in (13 / 25 : ℝ)..11 / 20, exR3 (1 / 26) v) +
    ∫ v in (11 / 20 : ℝ)..1, exR3 (1 / 2) v := by
  have hJ := fun a b => exJ_continuous.intervalIntegrable (μ := volume) a b
  have h1 := ex_gain_left
  have h2 := ex_gain_right
  have h3 := ex_gain_top
  rw [intervalIntegral.integral_sub (exR2_continuous.intervalIntegrable _ _) (hJ _ _)] at h1
  rw [intervalIntegral.integral_sub ((exR3_continuous _).intervalIntegrable _ _) (hJ _ _)] at h2 h3
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hJ 0 (1 / 2)) (hJ (1 / 2) (13 / 25))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hJ 0 (13 / 25))
    (hJ (13 / 25) (11 / 20))
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hJ 0 (11 / 20)) (hJ (11 / 20) 1)
  have hs0 : 0 < HStar exM (1 / 2) := HStar_pos exM (by norm_num)
  have k1 : exK exe1 (1 / 2) = 0 := by
    unfold exK exe1; rw [exF_b, exS_eq_b]; ring
  have k2 : exK exe1 (13 / 25) = exK exe2 (13 / 25) := by
    unfold exK exe1 exe2; rw [exF_c]; ring
  have k3 : exK exe2 (11 / 20) = -((exS0 (11 / 20) - exS2 (11 / 20)) *
      ((1 - exF (11 / 20)) / 2)) := by
    unfold exK exe2; rw [exF_d]; ring
  linarith

/-! ### The proposition -/

lemma exHalf_payment (j : Fin exM.m) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    rrSurplus exM (HStar exM) (effDist exM exHalf j) v = exS0 v ∧
    rrPayment exM (HStar exM) (effDist exM exHalf j) v = v * HStar exM v * exA v - exS0 v := by
  have h : ∀ u ∈ Icc (0 : ℝ) 1, rrAlloc exM (HStar exM) (effDist exM exHalf j) u =
      HStar exM u * exA u := fun u hu => by
    unfold rrAlloc; rw [exM_n1, pow_one, effDist_exHalf j hu.1 hu.2]
  have hs : rrSurplus exM (HStar exM) (effDist exM exHalf j) v = exS0 v :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hv.1] at hu; exact h u ⟨hu.1, hu.2.trans hv.2⟩
  refine ⟨hs, ?_⟩
  unfold rrPayment; rw [hs, h v hv]; ring

lemma exVisit_payment {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    rrSurplus exM exG (effDist exM exVisit 0) v = exS1 v ∧
    rrPayment exM exG (effDist exM exVisit 0) v = v * (exG v * exF1 v) - exS1 v := by
  have h : ∀ u ∈ Icc (0 : ℝ) 1, rrAlloc exM exG (effDist exM exVisit 0) u =
      exG u * exF1 u := fun u hu => by
    unfold rrAlloc; rw [exM_n1, pow_one, effDist_exVisit_zero hu.1 hu.2]
  have hs : rrSurplus exM exG (effDist exM exVisit 0) v = exS1 v :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hv.1] at hu; exact h u ⟨hu.1, hu.2.trans hv.2⟩
  refine ⟨hs, ?_⟩
  unfold rrPayment; rw [hs, h v hv]

lemma exVisit_surplus_ne {j : Fin exM.m} (hj : j ≠ 0) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    rrSurplus exM (HStar exM) (effDist exM exVisit j) v = exS2 v :=
  intervalIntegral.integral_congr fun u hu => by
    rw [uIcc_of_le hv.1] at hu
    unfold rrAlloc
    rw [exM_n1, pow_one, effDist_exVisit_ne hj hu.1 (hu.2.trans hv.2)]

lemma exHalf_rev (j : Fin exM.m) :
    rrSellerRev exM (HStar exM) exHalf j = 2 * ∫ v in (0 : ℝ)..1, exJ v := by
  unfold rrSellerRev
  rw [exM_n, exM_a]
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  rw [(exHalf_payment j hv).2, exM_f hv.1]
  change _ * (1 / 2) * _ = _
  unfold exJ; ring

lemma exVisit_rev : rrSellerRev exM exG exVisit 0 = 2 * ((∫ v in (0 : ℝ)..1 / 2, exJ v) +
    (∫ v in (1 / 2 : ℝ)..13 / 25, exR2 v) + (∫ v in (13 / 25 : ℝ)..11 / 20, exR3 (1 / 26) v) +
    ∫ v in (11 / 20 : ℝ)..1, exR3 (1 / 2) v) := by
  unfold rrSellerRev
  rw [exM_n, exM_a]
  congr 1
  have hθ : ∀ v, exVisit.θ 0 v = exθ v := fun v => by rw [exVisit_zero]
  have h1 := integral_congr_Ioo (a := 0) (b := 1 / 2)
    (f := fun v => rrPayment exM exG (effDist exM exVisit 0) v * exVisit.θ 0 v * exM.f v)
    (by norm_num) exJ_continuous fun v hv => by
      have hm : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, by linarith [hv.2]⟩
      have hS0 : exS0 v = exS2 v := (integral_congr_Ioo hm.1 exHF2_continuous fun u hu => by
        unfold exF2; rw [exe_low (hu.2.le.trans hv.2.le), sub_zero]).2
      rw [(exVisit_payment hm).2, hθ, exM_f hm.1, exG_mul_low hv.2, (exS1_low hm.1 hv.2.le).2]
      unfold exθ exJ exF2
      rw [ite_eq_right fun h => by linarith [h.1, hv.2], ite_eq_right fun h => by linarith [h.1, hv.2],
        exe_low hv.2.le, hS0]
      ring
  have h2 := integral_congr_Ioo (a := 1 / 2) (b := 13 / 25)
    (f := fun v => rrPayment exM exG (effDist exM exVisit 0) v * exVisit.θ 0 v * exM.f v)
    (by norm_num) exR2_continuous fun v hv => by
      have hm : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [(exVisit_payment hm).2, hθ, exM_f hm.1, exG_mul_mid hv.1.le hv.2,
        (exS1_mid hv.1.le hv.2.le).2]
      unfold exθ exR2
      rw [ite_eq_left ⟨hv.1, hv.2.le⟩]
      ring
  have h3 := integral_congr_Ioo (a := 13 / 25) (b := 11 / 20)
    (f := fun v => rrPayment exM exG (effDist exM exVisit 0) v * exVisit.θ 0 v * exM.f v)
    (by norm_num) (exR3_continuous (1 / 26)) fun v hv => by
      have hm : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [(exVisit_payment hm).2, hθ, exM_f hm.1, exG_mul_high hv.1.le, exS1_high hv.1.le]
      unfold exθ exR3
      rw [ite_eq_right fun h => by linarith [h.2, hv.1], ite_eq_left ⟨hv.1, hv.2.le⟩]
      ring
  have h4 := integral_congr_Ioo (a := 11 / 20) (b := 1)
    (f := fun v => rrPayment exM exG (effDist exM exVisit 0) v * exVisit.θ 0 v * exM.f v)
    (by norm_num) (exR3_continuous (1 / 2)) fun v hv => by
      have hm : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2.le⟩
      rw [(exVisit_payment hm).2, hθ, exM_f hm.1, exG_mul_high (by linarith [hv.1]),
        exS1_high (by linarith [hv.1])]
      unfold exθ exR3
      rw [ite_eq_right fun h => by linarith [h.2, hv.1], ite_eq_right fun h => by linarith [h.2, hv.1]]
      ring
  rw [← h1.2, ← h2.2, ← h3.2, ← h4.2,
    intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,
    intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1,
    intervalIntegral.integral_add_adjacent_intervals ((h1.1.trans h2.1).trans h3.1) h4.1]

/-- In this market `SPA(H*)^2` is not an equilibrium. -/
theorem exM_not_equilibrium : ¬ IsEquilibrium exM (hStarProfile exM) := by
  obtain ⟨κ, hκ⟩ := exists_exκ
  refine not_equilibrium_of_gain 0 (randSPA κ) fun θ θ' hθ hθ' => ?_
  let κs : Fin exM.m → ProbabilityMeasure (Icc (0 : ℝ) 1) :=
    Function.update (fun _ => kStar exM) 0 κ
  have hk0 : κs 0 = κ := Function.update_self _ _ _
  have hkj : ∀ {j}, j ≠ 0 → κs j = kStar exM := fun hj => Function.update_of_ne hj _ _
  have hprof : Function.update (hStarProfile exM) 0 (randSPA κ) = fun j => randSPA (κs j) := by
    funext j
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self, hk0]
    · rw [Function.update_of_ne hj, hkj hj]; rfl
  have hstar : resCDF (kStar exM) = HStar exM := funext (resCDF_kStar exM)
  -- the continuation on the path
  have hon : IsSRL exM (fun _ => randSPA (kStar exM)) exHalf := by
    unfold IsSRL
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun v hv j k _ => le_of_eq ?_
    rw [lSurplus_randSPA exM _ (vs_effDist_monotoneOn _ _) hv.2,
      lSurplus_randSPA exM _ (vs_effDist_monotoneOn _ _) hv.2, hstar,
      (exHalf_payment j hv).1, (exHalf_payment k hv).1]
  -- the continuation after the deviation
  have hoff : IsSRL exM (fun j => randSPA (κs j)) exVisit := by
    unfold IsSRL
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun v hv => ?_
    have hv0 : (0 : ℝ) ≤ v := hv.1
    have h0 : lSurplus exM (randSPA (κs 0)) (effDist exM exVisit 0) v = exS1 v := by
      rw [lSurplus_randSPA exM _ (vs_effDist_monotoneOn _ _) hv.2, hk0, hκ]
      exact (exVisit_payment hv).1
    have hj : ∀ j, j ≠ 0 → lSurplus exM (randSPA (κs j)) (effDist exM exVisit j) v = exS2 v :=
      fun j hj => by
        rw [lSurplus_randSPA exM _ (vs_effDist_monotoneOn _ _) hv.2, hkj hj, hstar]
        exact exVisit_surplus_ne hj hv
    by_cases hin : v ∈ Ioc (1 / 2 : ℝ) (13 / 25)
    · have hS := (exS1_mid hin.1.le hin.2).2
      have hσ := exσ_nonneg hin.1.le hin.2
      intro j k hpos
      have hj0 : j = 0 := by
        by_contra hne
        rw [exVisit_ne hne] at hpos
        have h1 : exθ v = 1 := ite_eq_left hin
        simp only [h1, sub_self, lt_irrefl] at hpos
      subst hj0
      by_cases hk : k = 0
      · subst hk; exact le_rfl
      · rw [h0, hj k hk]; linarith
    · have hS : exS1 v = exS2 v := by
        rcases le_or_gt v (1 / 2) with h | h
        · exact (exS1_low hv0 h).2
        · exact exS1_high (le_of_not_ge fun h' => hin ⟨h, h'⟩)
      have hall : ∀ j, lSurplus exM (randSPA (κs j)) (effDist exM exVisit j) v = exS2 v :=
        fun j => by
          by_cases h : j = 0
          · subst h; rw [h0, hS]
          · exact hj j h
      intro j k _
      rw [hall j, hall k]
  have r1 := random_unique (fun _ => kStar exM) hθ' hon 0
  rw [hprof] at hθ
  have r2 := random_unique κs hθ hoff 0
  rw [hk0] at r2
  change lSellerRev exM (randSPA (kStar exM)) θ' 0 < _
  rw [r1, r2, lSellerRev_randSPA, lSellerRev_randSPA, hstar, hκ, exHalf_rev, exVisit_rev]
  linarith [ex_gain]

/-- **Proposition 3(ii).** With two sellers, two buyers and `a = 0`, there is a value distribution
for which `ψ_2` is nondecreasing on `[v*, 1]` and at most zero below `v*`, and yet `SPA(H*)^2` is not
an equilibrium. Nor is there an equilibrium in which both sellers offer `SPA(H)`, for any `H`. -/
theorem proposition3_ii : ∃ M : Market, M.m = 2 ∧ M.n = 2 ∧ M.a = 0 ∧
    MonotoneOn M.psi (Icc (rrVStar M) 1) ∧ (∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0) ∧
    ¬ IsEquilibrium M (hStarProfile M) ∧
    ∀ κ : ProbabilityMeasure (Icc (0 : ℝ) 1), ¬ IsEquilibrium M (fun _ => randSPA κ) :=
  ⟨exM, rfl, rfl, rfl, exM_P1, exM_P2, exM_not_equilibrium, fun _ h =>
    exM_not_equilibrium (((theorem1_ii exM h).2.2 (kStar exM)).mpr
      ⟨fun v _ => resCDF_kStar exM v,
        intervalIntegral.integral_congr fun v _ => resCDF_kStar exM v⟩)⟩

end CompetingLotteries

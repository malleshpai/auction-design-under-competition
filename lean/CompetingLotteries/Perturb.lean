import CompetingLotteries.Equilibrium
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Real-analysis tools for small changes in a lottery

* `runaway`, `runaway_quant`: if a surplus advantage `S` grows whenever a quantity `U` is below a
  threshold, and `U` falls whenever `S` is positive, then `U` never returns to the threshold.
* `weak_small`: integrals of `g * φ` are small if the primitive of `φ` is much smaller than `φ`.
* `pow_indef`: powers of indefinite integrals.
* `posPart_indef`: the positive part of an indefinite integral.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

lemma integral_mono_Ioo_ae {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ x, x ∈ Ioo a b → f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  refine intervalIntegral.integral_mono_ae_restrict hab hf hg ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have ha : ∀ᵐ y : ℝ, y ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ y : ℝ, y ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [h, ha, hb] with x hx hxa hxb hmem
  exact hx ⟨lt_of_le_of_ne hmem.1 (Ne.symm hxa), lt_of_le_of_ne hmem.2 hxb⟩

lemma runaway {L T : ℝ} {U S : ℝ → ℝ} (hU : ContinuousOn U (Icc 0 L))
    (h1 : ∀ x y, 0 ≤ x → x < y → y ≤ L → (∀ z ∈ Icc x y, U z < T) → S x < S y)
    (h2 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → (∀ z ∈ Ioo x y, 0 < S z) → U y ≤ U x)
    (hS0 : 0 ≤ S 0) (hU0 : U 0 < T) :
    ∀ x ∈ Ioc 0 L, 0 < S x ∧ U x ≤ U 0 := by
  have key : ∀ z ∈ Icc 0 L, U z < T := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z₁, hz₁, hTz₁⟩ := hcon
    set A : Set ℝ := Icc 0 L ∩ U ⁻¹' Ici T with hA
    have hAcl : IsClosed A := hU.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hAne : A.Nonempty := ⟨z₁, hz₁, hTz₁⟩
    have hAbd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
    have hmem : sInf A ∈ A := hAcl.csInf_mem hAne hAbd
    set z₀ := sInf A
    have hlt : ∀ x, 0 ≤ x → x < z₀ → U x < T := by
      intro x hx0 hx
      by_contra h
      exact absurd (csInf_le hAbd ⟨⟨hx0, hx.le.trans hmem.1.2⟩, not_lt.mp h⟩) (not_le.mpr hx)
    have hSpos : ∀ x ∈ Ioo 0 z₀, 0 < S x := fun x hx =>
      hS0.trans_lt (h1 0 x le_rfl hx.1 (hx.2.le.trans hmem.1.2)
        fun z hz => hlt z hz.1 (hz.2.trans_lt hx.2))
    have := h2 0 z₀ le_rfl hmem.1.1 hmem.1.2 hSpos
    exact absurd hmem.2 (not_le.mpr (this.trans_lt hU0))
  have hpos : ∀ x ∈ Ioc 0 L, 0 < S x := fun x hx =>
    hS0.trans_lt (h1 0 x le_rfl hx.1 hx.2 fun z hz => key z ⟨hz.1, hz.2.trans hx.2⟩)
  exact fun x hx => ⟨hpos x hx,
    h2 0 x le_rfl hx.1.le hx.2 fun z hz => hpos z ⟨hz.1, hz.2.le.trans hx.2⟩⟩

lemma runaway_quant {L T k c : ℝ} (hL : 0 < L) (hk : 0 < k) (hc : 0 < c) {U S : ℝ → ℝ}
    (hU : ContinuousOn U (Icc 0 L))
    (h1 : ∀ x y e, 0 ≤ x → x < y → y ≤ L → 0 ≤ e → (∀ z ∈ Icc x y, U z ≤ T - e) →
      k * e * (y - x) ≤ S y - S x)
    (h2 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → (∀ z ∈ Ioo x y, 0 < S z) → U y ≤ U x - c * (y - x))
    (hS0 : 0 ≤ S 0) (hU0 : U 0 < T) : k * c * L ^ 2 / 4 ≤ S L := by
  have h1' : ∀ x y, 0 ≤ x → x < y → y ≤ L → (∀ z ∈ Icc x y, U z < T) → S x < S y := by
    intro x y hx hxy hy hz
    obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le)
      (hU.mono (Icc_subset_Icc hx hy))
    have hw' := hz w hw
    have := h1 x y (T - U w) hx hxy hy (by linarith) (fun z hz => by
      have : U z ≤ U w := hmax hz
      linarith)
    have : 0 < k * (T - U w) * (y - x) := by
      have : 0 < T - U w := by linarith
      have : 0 < y - x := by linarith
      positivity
    linarith
  have h2' : ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → (∀ z ∈ Ioo x y, 0 < S z) → U y ≤ U x := by
    intro x y hx hxy hy hz
    have := h2 x y hx hxy hy hz
    have : 0 ≤ c * (y - x) := mul_nonneg hc.le (by linarith)
    linarith
  have hrun := runaway hU h1' h2' hS0 hU0
  have hhalf := (hrun (L / 2) ⟨by linarith, by linarith⟩).1
  have h3 := h1 (L / 2) L (c * L / 2) (by linarith) (by linarith) le_rfl (by positivity)
    (fun z hz => by
      have hz0 : 0 ≤ z := by linarith [hz.1]
      have := h2 0 z le_rfl hz0 hz.2 fun w hw => (hrun w ⟨hw.1, hw.2.le.trans hz.2⟩).1
      have h4 : c * (L / 2) ≤ c * (z - 0) := mul_le_mul_of_nonneg_left (by linarith [hz.1]) hc.le
      linarith)
  nlinarith

/-- If `φ` is bounded by `B` and its primitive `w` by `B'`, then `∫ g φ` is at most `ε B` plus a
multiple of `B'` that depends only on `g` and `ε`. -/
lemma weak_small {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ w : ℝ → ℝ) (B B' : ℝ), IntervalIntegrable φ volume a b →
      ContinuousOn w (Icc a b) → (∀ x ∈ Icc a b, w x - w a = ∫ t in a..x, φ t) →
      (∀ᵐ x, x ∈ Ioc a b → |φ x| ≤ B) → (∀ x ∈ Icc a b, |w x| ≤ B') → 0 ≤ B →
      |∫ x in a..b, g x * φ x| ≤ ε * B * (b - a) + C * B' := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b g hg ε hε
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (f := fun x => p.eval x) p.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (f := fun x => p.derivative.eval x) p.derivative.continuous.continuousOn
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ a ⟨le_rfl, hab⟩)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ a ⟨le_rfl, hab⟩)
  refine ⟨2 * C₁ + C₂ * (b - a), by have := sub_nonneg.mpr hab; positivity, ?_⟩
  intro φ w B B' hφ hw hprim hB hB' hB0
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hB' a ⟨le_rfl, hab⟩)
  have hibp := vs_indef_integral_mul_sub hab (F := fun x => p.eval x)
    (f := fun x => p.derivative.eval x) (G := w) (g := φ)
    p.derivative.continuous.continuousOn.intervalIntegrable hφ p.continuous.continuousOn hw
    (fun x _ => (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Polynomial.hasDerivAt p t)
      p.derivative.continuous.continuousOn.intervalIntegrable).symm) hprim
  have hi1 : IntervalIntegrable (fun t => p.derivative.eval t * w t) volume a b :=
    (p.derivative.continuous.continuousOn.mul (by rwa [huIcc])).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => p.eval t * φ t) volume a b :=
    hφ.continuousOn_mul p.continuous.continuousOn
  have hi3 : IntervalIntegrable (fun t => g t * φ t) volume a b :=
    hφ.continuousOn_mul (by rwa [huIcc])
  rw [intervalIntegral.integral_add hi1 hi2] at hibp
  have e1 : ∫ x in a..b, g x * φ x =
      (∫ x in a..b, (g x - p.eval x) * φ x) + ∫ x in a..b, p.eval x * φ x := by
    rw [← intervalIntegral.integral_add
      (hφ.continuousOn_mul (by rw [huIcc]; exact hg.sub p.continuous.continuousOn)) hi2]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have b1 : |∫ x in a..b, (g x - p.eval x) * φ x| ≤ ε * B * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b)
      (C := ε * B) (f := fun x => (g x - p.eval x) * φ x) (by
        filter_upwards [hB] with x hx hmem
        rw [uIoc_of_le hab] at hmem
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := (hp x (Ioc_subset_Icc_self hmem)).le
        rw [abs_sub_comm] at h1
        exact mul_le_mul h1 (hx hmem) (abs_nonneg _) hε.le)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at this
  have b2 : |∫ x in a..b, p.derivative.eval x * w x| ≤ C₂ * B' * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C₂ * B') (f := fun x => p.derivative.eval x * w x) (fun x hx => by
        rw [uIoc_of_le hab] at hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC₂ x (Ioc_subset_Icc_self hx)) (hB' x (Ioc_subset_Icc_self hx))
          (abs_nonneg _) hC₂0)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at this
  have b3 : |p.eval b * w b| ≤ C₁ * B' := by
    rw [abs_mul]
    exact mul_le_mul (hC₁ b ⟨hab, le_rfl⟩) (hB' b ⟨hab, le_rfl⟩) (abs_nonneg _) hC₁0
  have b4 : |p.eval a * w a| ≤ C₁ * B' := by
    rw [abs_mul]
    exact mul_le_mul (hC₁ a ⟨le_rfl, hab⟩) (hB' a ⟨le_rfl, hab⟩) (abs_nonneg _) hC₁0
  rw [e1]
  rw [abs_le] at *
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- Powers of an indefinite integral are indefinite integrals. -/
lemma pow_indef {a b : ℝ} (hab : a ≤ b) {F g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hF : ContinuousOn F (Icc a b)) (hFg : ∀ x ∈ Icc a b, F x - F a = ∫ t in a..x, g t) (k : ℕ) :
    ∀ x ∈ Icc a b, F x ^ (k + 1) - F a ^ (k + 1) =
      ∫ t in a..x, ((k : ℝ) + 1) * (F t ^ k * g t) := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  induction k with
  | zero => intro x hx; simpa using hFg x hx
  | succ k ih =>
    intro x hx
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    have hsub' : uIcc a x ⊆ uIcc a b := by rwa [huIcc, uIcc_of_le hx.1]
    have hgk : ∀ j : ℕ, IntervalIntegrable (fun t => ((j : ℝ) + 1) * (F t ^ j * g t))
        volume a x := fun j =>
      ((hg.mono_set hsub').continuousOn_mul (by
        rw [uIcc_of_le hx.1]; exact (hF.mono hsub).pow j)).const_mul _
    have h := vs_indef_integral_mul_sub hx.1 (F := fun t => F t ^ (k + 1)) (G := F)
      (hgk k) (hg.mono_set hsub') ((hF.mono hsub).pow _) (hF.mono hsub)
      (fun y hy => ih y (hsub hy)) (fun y hy => hFg y (hsub hy))
    rw [pow_succ (F x) (k + 1), pow_succ (F a) (k + 1), h]
    exact intervalIntegral.integral_congr fun t _ => by push_cast; ring

/-- Let `S` be an indefinite integral of `φ`, and let `θ` be one where `S > 0` and zero where
`S < 0`. Then the positive part of `S` is an indefinite integral of `θ φ`. -/
lemma posPart_indef {a b : ℝ} (hab : a ≤ b) {S φ θ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume a b)
    (hS : ∀ x ∈ Icc a b, S x - S a = ∫ t in a..x, φ t)
    (hθ : ∀ᵐ x, x ∈ Icc a b → (0 < S x → θ x = 1) ∧ (S x < 0 → θ x = 0)) :
    ∀ x ∈ Icc a b, max (S x) 0 - max (S a) 0 = ∫ t in a..x, φ t * θ t := by
  set I : ℝ → ℝ := fun x => S a + ∫ t in a..x, φ t with hI
  have hIS : ∀ x ∈ Icc a b, I x = S x := fun x hx => by have := hS x hx; simp only [hI]; linarith
  have hac0 : AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, φ t) a b :=
    hφ.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hacc : AbsolutelyContinuousOnInterval (fun _ : ℝ => S a) a b :=
    ((LipschitzWith.const (S a)).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval I a b := hacc.add hac0
  have hlip : LipschitzWith 1 (fun x : ℝ => max x 0) := LipschitzWith.id.max_const 0
  have hacp : AbsolutelyContinuousOnInterval (fun x => max (I x) 0) a b :=
    hlip.comp_absolutelyContinuousOnInterval hac
  have hacm : AbsolutelyContinuousOnInterval (fun x => max (-I x) 0) a b :=
    hlip.comp_absolutelyContinuousOnInterval hac.neg
  have hderiv : ∀ᵐ x, x ∈ Ioo a b → deriv (fun x => max (I x) 0) x = φ x * θ x := by
    filter_upwards [hacp.ae_differentiableAt, hacm.ae_differentiableAt,
      hφ.ae_hasDerivAt_integral, hθ] with x hp hm hd hθx hx
    have hx' : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx
    have hxI := Ioo_subset_Icc_self hx
    have hdI : HasDerivAt I (φ x) x := (hd hx' a (by simp)).const_add _
    obtain ⟨h1, h0⟩ := hθx hxI
    rw [← hIS x hxI] at h1 h0
    rcases lt_trichotomy (I x) 0 with hneg | hz | hpos
    · rw [h0 hneg, mul_zero]
      have : (fun x => max (I x) 0) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hdI.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
        exact max_eq_right (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have d1 : deriv (fun x => max (I x) 0) x = 0 := by
        apply IsLocalMin.deriv_eq_zero
        exact Eventually.of_forall fun y => by simp [hz]
      have d2 : deriv (fun x => max (-I x) 0) x = 0 := by
        apply IsLocalMin.deriv_eq_zero
        exact Eventually.of_forall fun y => by simp [hz]
      have e1 := (hp hx').hasDerivAt
      have e2 := (hm hx').hasDerivAt
      rw [d1] at e1; rw [d2] at e2
      have e3 : HasDerivAt I (0 - 0) x := by
        refine (e1.sub e2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp only [Pi.sub_apply]
        rcases le_total (I y) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [d1, hdI.unique e3]; ring
    · rw [h1 hpos, mul_one]
      have : (fun x => max (I x) 0) =ᶠ[𝓝 x] I := by
        filter_upwards [hdI.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
        exact max_eq_left (le_of_lt hy)
      rw [this.deriv_eq, hdI.deriv]
  intro x hx
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  have h := (hacp.mono hsub).integral_deriv_eq_sub
  simp only [hIS x hx, hIS a ⟨le_rfl, hab⟩] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae ?_
  have hb : ∀ᵐ y : ℝ, y ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hderiv, hb] with y hy hyb hmem
  rw [uIoc_of_le hx.1] at hmem
  exact hy ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hx.2) hyb⟩

/-- Second-order expansion of a power on `[0, 1]`. -/
lemma pow_expand (k : ℕ) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |y ^ k - x ^ k - k * x ^ (k - 1) * (y - x)| ≤ (k : ℝ) ^ 2 * (y - x) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : |x ^ k| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hx.1 k)]; exact pow_le_one₀ hx.1 hx.2
    have hxk' : |x ^ (k - 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2
    have hid : y ^ (k + 1) - x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) * (y - x) =
        y * (y ^ k - x ^ k - k * x ^ (k - 1) * (y - x)) + k * x ^ (k - 1) * (y - x) ^ 2 := by
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [hid]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc |y * (y ^ k - x ^ k - k * x ^ (k - 1) * (y - x)) + k * x ^ (k - 1) * (y - x) ^ 2|
        ≤ |y * (y ^ k - x ^ k - k * x ^ (k - 1) * (y - x))| + |k * x ^ (k - 1) * (y - x) ^ 2| :=
          abs_add_le _ _
      _ ≤ 1 * ((k : ℝ) ^ 2 * (y - x) ^ 2) + k * 1 * (y - x) ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hy.1, abs_of_nonneg hk,
            abs_of_nonneg (sq_nonneg (y - x))]
          gcongr
          exact hy.2
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (y - x) ^ 2 := by
          push_cast; nlinarith [sq_nonneg (y - x), mul_nonneg hk (sq_nonneg (y - x))]

end CompetingLotteries

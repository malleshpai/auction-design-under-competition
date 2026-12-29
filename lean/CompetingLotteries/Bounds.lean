import CompetingLotteries.Continuation

/-!
# Bounds on the response of buyers to a small change in the lottery

The extra traffic `u` of seller `0` is of order `δ` (`Pert.u_bound`), their surplus advantage `S` is
of order `δ²` (`Pert.S_bound`), and `u` is at least `δ ζ` up to smaller terms (`Pert.u_lower_right`,
`Pert.u_lower_left`).
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

lemma pow_gap {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 / 2 ≤ y) :
    (1 / 2 : ℝ) ^ (N - 1) * (y - x) ≤ y ^ N - x ^ N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : x ^ k ≤ y ^ k := pow_le_pow_left₀ hx hxy k
  have h2 : (1 / 2 : ℝ) ^ k ≤ y ^ k := pow_le_pow_left₀ (by norm_num) hy k
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hxy)
  have h4 := mul_le_mul_of_nonneg_right h1 hx
  rw [pow_succ, pow_succ]
  nlinarith

lemma A_ge_half (M : Market) {v : ℝ} (hv : v ≤ 1) : 1 / 2 ≤ M.A v := by
  have hF := M.F_mem_Icc_Iic hv
  have hm : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have : (1 - M.F v) / M.m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ M.m_pos_real two_pos]; nlinarith [hF.1]
  unfold Market.A; linarith

lemma one_le_n_sub_one (M : Market) : 1 ≤ M.n - 1 := by have := M.hn; omega

lemma cast_n_sub_one (M : Market) : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
  rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]

/-- The allocation at a mechanism depends on the bid distribution only above its reserve. -/
lemma alloc_congr (M : Market) (mech : HierarchicalMech) {F F' : ℝ → ℝ}
    (h : ∀ w, mech.r ≤ w → w ≤ 1 → F w = F' w) {v : ℝ} (hv : v ≤ 1) :
    alloc M mech F v = alloc M mech F' v := by
  unfold alloc
  split_ifs with hvr
  · rfl
  · cases hfind : mech.pools.find? (fun I => decide (I.α < v ∧ v < I.β)) with
    | none => simp only; rw [h v (not_lt.mp hvr) hv]
    | some I =>
      have hI := List.mem_of_find?_eq_some hfind
      have hin := mech.hpools_in I hI
      simp only
      rw [h I.α hin.1 (I.hαβ.le.trans hin.2), h I.β (hin.1.trans I.hαβ.le) hin.2]

lemma lAlloc_diff_le (M : Market) (lam : Lottery) {F F' : ℝ → ℝ} {l T : ℝ} (hl1 : l ≤ 1)
    (hT : 0 ≤ T) (hm : MonotoneOn F (Iic 1)) (hm' : MonotoneOn F' (Iic 1))
    (hF : ∀ v ≤ 1, F v ∈ Icc (0 : ℝ) 1) (hF' : ∀ v ≤ 1, F' v ∈ Icc (0 : ℝ) 1)
    (hlam : ∀ᵐ mech ∂(lam : Measure HierarchicalMech), l ≤ mech.r)
    (hd : ∀ v ∈ Icc l 1, |F v - F' v| ≤ T) {v : ℝ} (hv : v ≤ 1) :
    |lAlloc M lam F v - lAlloc M lam F' v| ≤ ((M.n : ℝ) - 1) * T := by
  have hc : ∀ G : ℝ → ℝ, lAlloc M lam G v = lAlloc M lam (fun w => G (max w l)) v := by
    intro G
    unfold lAlloc
    refine integral_congr_ae ?_
    filter_upwards [hlam] with mech hmech
    exact alloc_congr M mech (fun w hw _ => by rw [max_eq_left (hmech.trans hw)]) hv
  rw [hc F, hc F']
  have hmax : ∀ w ≤ (1 : ℝ), max w l ≤ 1 := fun w hw => max_le hw hl1
  exact abs_lAlloc_sub_lAlloc_le M lam hT
    (fun x hx y hy hxy => hm (hmax x hx) (hmax y hy) (max_le_max_right l hxy))
    (fun x hx y hy hxy => hm' (hmax x hx) (hmax y hy) (max_le_max_right l hxy))
    (fun w hw => hF _ (hmax w hw)) (fun w hw => hF' _ (hmax w hw))
    (fun w hw => hd _ ⟨le_max_right _ _, hmax w hw⟩) hv

namespace Pert

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ)

lemma φ_eq (v : ℝ) : P.φ v = resCDF κ v * (P.F1 v ^ (M.n - 1) - P.Fr v ^ (M.n - 1)) +
    δ * (P.X v - resCDF κ v * P.F1 v ^ (M.n - 1)) := by
  unfold φ rrAlloc; ring

lemma F1_eq (v : ℝ) : P.F1 v = M.A v - P.u v := by unfold u; ring

/-- Where seller `0` has much more traffic than a rival, their advantage falls, and conversely. -/
lemma φ_sign {s : ℝ} (hs : s = 1 ∨ s = -1) {C v : ℝ} (hC : 1 ≤ C) (hv : v ≤ 1)
    (hH : 0 < resCDF κ v) (hX : P.X v ≤ C * resCDF κ v)
    (hu : δ * C < (1 / 2 : ℝ) ^ (M.n - 1 - 1) * (s * P.u v)) : s * P.φ v < 0 := by
  have hN := one_le_n_sub_one M
  have hA := A_ge_half M hv
  have hm1 := M.m_sub_one_pos_real
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ (M.n - 1 - 1) := by positivity
  have hF1 := P.F1_mem hv
  have hFr := P.Fr_mem hv
  have hX0 := P.X_nonneg hv
  have hp1 : P.F1 v ^ (M.n - 1) ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hF1.1 _, pow_le_one₀ hF1.1 hF1.2⟩
  have hsu : 0 < s * P.u v := by
    have : 0 ≤ δ * C := mul_nonneg hδ0 (by linarith)
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.mp h)
    linarith
  have hdq : P.Fr v - P.F1 v = P.u v + P.u v / ((M.m : ℝ) - 1) := by
    rw [P.Fr_eq, P.F1_eq]; ring
  rw [P.φ_eq]
  rcases hs with rfl | rfl
  · rw [one_mul] at hsu hu ⊢
    have hq : 0 < P.u v / ((M.m : ℝ) - 1) := div_pos hsu hm1
    have h1 := pow_gap hN hF1.1 (by linarith : P.F1 v ≤ P.Fr v) (by rw [P.Fr_eq]; linarith)
    rw [hdq] at h1
    have h2 : (1 / 2 : ℝ) ^ (M.n - 1 - 1) * P.u v ≤ P.Fr v ^ (M.n - 1) - P.F1 v ^ (M.n - 1) := by
      nlinarith
    have h3 : δ * (P.X v - resCDF κ v * P.F1 v ^ (M.n - 1)) ≤ δ * (C * resCDF κ v) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hH.le hp1.1]) hδ0
    nlinarith
  · have hu0 : P.u v < 0 := by linarith
    have hq : P.u v / ((M.m : ℝ) - 1) < 0 := div_neg_of_neg_of_pos hu0 hm1
    have h1 := pow_gap hN hFr.1 (by linarith : P.Fr v ≤ P.F1 v) (by rw [P.F1_eq]; linarith)
    have h2 : (1 / 2 : ℝ) ^ (M.n - 1 - 1) * (-P.u v) ≤
        P.F1 v ^ (M.n - 1) - P.Fr v ^ (M.n - 1) := by
      nlinarith
    have h3 : -(δ * (C * resCDF κ v)) ≤ δ * (P.X v - resCDF κ v * P.F1 v ^ (M.n - 1)) := by
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hδ0
      nlinarith [mul_le_mul_of_nonneg_left hp1.2 hH.le]
    nlinarith

lemma slope_signed {s : ℝ} (hs : s = 1 ∨ s = -1) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1)
    (hS : ∀ z ∈ Ioo x y, 0 < s * P.S z) : s * P.u y ≤ s * P.u x := by
  rcases hs with rfl | rfl
  · have := P.slope_pos_weak hxy hy (fun z hz => by simpa using hS z hz); linarith
  · have := P.slope_neg_weak hxy hy (fun z hz => by linarith [hS z hz]); linarith

lemma slope_signed_quant {s c : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : ∀ t ∈ Icc M.a 1, c ≤ M.f t / M.m) {x y : ℝ} (hx : M.a ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hS : ∀ z ∈ Ioo x y, 0 < s * P.S z) : s * P.u y ≤ s * P.u x - c * (y - x) := by
  have hc' : ∀ t ∈ Ioo x y, c ≤ M.f t / M.m := fun t ht => hc t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  have ha' : ∀ t ∈ Ioo x y, t < M.a → c ≤ 0 := fun t ht h => absurd h (not_lt.mpr (hx.trans ht.1.le))
  rcases hs with rfl | rfl
  · have := P.slope_pos hxy hy hc' (fun z hz => by simpa using hS z hz) ha'; linarith
  · have := P.slope_neg hxy hy hc' (fun z hz => by linarith [hS z hz]) ha'; linarith

lemma S_signed_lt {s : ℝ} {x y : ℝ} (hxy : x < y) (hy : y ≤ 1)
    (h : ∀ z ∈ Ioo x y, s * P.φ z < 0) : s * P.S y < s * P.S x := by
  have h1 := P.S_sub (hxy.le.trans hy) hy
  have h2 := intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun z => -(s * P.φ z)) (((P.φ_intervalIntegrable (hxy.le.trans hy) hy).const_mul s).neg)
    (fun z hz => by have := h z hz; linarith) hxy
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, ← h1] at h2
  linarith

/-- One-sided version of `u_bound`; `s = ±1` is the side. -/
lemma u_bound_signed {s : ℝ} (hs : s = 1 ∨ s = -1) {b C T : ℝ} (hC : 1 ≤ C)
    (hH : ∀ v ∈ Ioc b 1, 0 < resCDF κ v) (hX : ∀ v ∈ Ioc b 1, P.X v ≤ C * resCDF κ v)
    (hT : δ * C ≤ (1 / 2 : ℝ) ^ (M.n - 1 - 1) * T)
    (hbase : T < s * P.u b → 0 < s * P.S b → False) :
    ∀ v ∈ Icc b 1, s * P.u v ≤ T := by
  have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ (M.n - 1 - 1) := by positivity
  have hT0 : 0 ≤ T := by
    have : 0 ≤ δ * C := mul_nonneg δ.2.1 (by linarith)
    by_contra h
    have := mul_neg_of_pos_of_neg hk (not_le.mp h)
    linarith
  have hφ : ∀ v ∈ Ioc b 1, T < s * P.u v → s * P.φ v < 0 := fun v hv h =>
    P.φ_sign hs hC hv.2 (hH v hv) (hX v hv) (hT.trans_lt (mul_lt_mul_of_pos_left h hk))
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  intro v hv
  by_contra hcon
  push Not at hcon
  rcases le_or_gt (s * P.S v) 0 with hS | hS
  · -- run to the right
    rcases hv.2.eq_or_lt with rfl | hv1
    · rw [P.u_one, mul_zero] at hcon; linarith
    have hrun := runaway (L := 1 - v) (T := -T) (U := fun x => -(s * P.u (v + x)))
      (S := fun x => -(s * P.S (v + x)))
      ((((P.u_cont.comp (continuous_const_add _).continuousOn (fun x hx => by
        have := hx.2; simp only [mem_Iic]; linarith)).const_smul s)).neg)
      (fun x y hx hxy hy hz => by
        have := P.S_signed_lt (s := s) (x := v + x) (y := v + y) (by linarith) (by linarith)
          (fun z hz' => hφ z ⟨by linarith [hv.1, hz'.1], by linarith [hz'.2]⟩ (by
            have := hz (z - v) ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
            rw [add_sub_cancel] at this; linarith))
        linarith)
      (fun x y hx hxy hy hz => by
        have := P.slope_signed hs' (x := v + x) (y := v + y) (by linarith) (by linarith)
          (fun z hz' => by
            have := hz (z - v) ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
            rw [add_sub_cancel] at this; linarith)
        linarith)
      (by simp only [add_zero]; linarith) (by simp only [add_zero]; linarith)
      (1 - v) ⟨by linarith, le_rfl⟩
    have h2 := hrun.2
    simp only [add_sub_cancel, P.u_one, mul_zero, neg_zero, add_zero] at h2
    linarith
  · -- run to the left
    rcases hv.1.eq_or_lt with rfl | hbv
    · exact hbase hcon hS
    have hrun := runaway (L := v - b) (T := -T) (U := fun x => -(s * P.u (v - x)))
      (S := fun x => s * P.S (v - x))
      ((((P.u_cont.comp (continuous_sub_left _).continuousOn (fun x hx => by
        have := hx.1; have := hv.2; simp only [mem_Iic]; linarith)).const_smul s)).neg)
      (fun x y hx hxy hy hz => by
        have := P.S_signed_lt (s := s) (x := v - y) (y := v - x) (by linarith) (by linarith [hv.2])
          (fun z hz' => hφ z ⟨by linarith [hz'.1], by linarith [hz'.2, hv.2]⟩ (by
            have := hz (v - z) ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
            rw [sub_sub_cancel] at this; linarith))
        linarith)
      (fun x y hx hxy hy hz => by
        have := P.slope_signed hs (x := v - y) (y := v - x) (by linarith) (by linarith [hv.2])
          (fun z hz' => by
            have := hz (v - z) ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
            rwa [sub_sub_cancel] at this)
        linarith)
      (by simp only [sub_zero]; linarith) (by simp only [sub_zero]; linarith)
      (v - b) ⟨by linarith, le_rfl⟩
    simp only [sub_sub_cancel, sub_zero] at hrun
    exact hbase (by linarith [hrun.2]) hrun.1

/-- The extra traffic is at most `T`, a multiple of `δ`. -/
lemma u_bound {b C T : ℝ} (hC : 1 ≤ C)
    (hH : ∀ v ∈ Ioc b 1, 0 < resCDF κ v) (hX : ∀ v ∈ Ioc b 1, P.X v ≤ C * resCDF κ v)
    (hT : δ * C ≤ (1 / 2 : ℝ) ^ (M.n - 1 - 1) * T)
    (hbase : ∀ s : ℝ, s = 1 ∨ s = -1 → T < s * P.u b → 0 < s * P.S b → False) :
    ∀ v ∈ Icc b 1, |P.u v| ≤ T := by
  intro v hv
  have h1 := P.u_bound_signed (Or.inl rfl) hC hH hX hT (hbase 1 (Or.inl rfl)) v hv
  have h2 := P.u_bound_signed (Or.inr rfl) hC hH hX hT (hbase (-1) (Or.inr rfl)) v hv
  rw [abs_le]; constructor <;> linarith

/-- The surplus advantage is at most `B L`, where `B` bounds the winning-probability advantage and
`L` is a length on which `u` would have to change by more than `2 T`. -/
lemma S_bound {c T B L : ℝ} (hc : ∀ t ∈ Icc M.a 1, c ≤ M.f t / M.m) (hL : 0 < L)
    (hcL : 2 * T < c * L) (hL2 : 2 * L ≤ 1 - M.a)
    (hu : ∀ v ∈ Icc M.a 1, P.S v ≠ 0 → |P.u v| ≤ T) (hB : ∀ v ∈ Icc M.a 1, |P.φ v| ≤ B) :
    ∀ v ∈ Icc M.a 1, |P.S v| ≤ B * L := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 ⟨M.ha1.le, le_rfl⟩)
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ v ∈ Icc M.a 1, s * P.S v ≤ B * L := by
    intro s hs v hv
    rcases le_or_gt (s * P.S v) 0 with h | hpos
    · exact h.trans (mul_nonneg hB0 hL.le)
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hub : ∀ w ∈ Icc M.a 1, 0 < s * P.S w → |s * P.u w| ≤ T := fun w hw h => by
      rw [abs_mul, hsabs, one_mul]
      exact hu w hw (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
    obtain ⟨z, hz, hzL, hzS⟩ : ∃ z ∈ Icc M.a 1, |v - z| ≤ L ∧ s * P.S z ≤ 0 := by
      by_contra hcon
      push Not at hcon
      rcases le_or_gt (v + L) 1 with h1 | h1
      · have hmem : v + L ∈ Icc M.a 1 := ⟨by linarith [hv.1], h1⟩
        have h2 := P.slope_signed_quant hs hc hv.1 (by linarith : v ≤ v + L) h1
          (fun z hz => hcon z ⟨hv.1.trans hz.1.le, hz.2.le.trans h1⟩ (by
            rw [abs_le]; constructor <;> linarith [hz.1, hz.2]))
        have h3 := abs_le.mp (hub v hv hpos)
        have h4 := abs_le.mp (hub _ hmem (hcon _ hmem (by
          rw [abs_le]; constructor <;> linarith)))
        rw [add_sub_cancel_left] at h2
        linarith [h3.2, h4.1]
      · have h1' : M.a ≤ v - L := by linarith
        have hmem : v - L ∈ Icc M.a 1 := ⟨h1', by linarith [hv.2]⟩
        have h2 := P.slope_signed_quant hs hc h1' (by linarith : v - L ≤ v) hv.2
          (fun z hz => hcon z ⟨h1'.trans hz.1.le, hz.2.le.trans hv.2⟩ (by
            rw [abs_le]; constructor <;> linarith [hz.1, hz.2]))
        have h3 := abs_le.mp (hub v hv hpos)
        have h4 := abs_le.mp (hub _ hmem (hcon _ hmem (by
          rw [abs_le]; constructor <;> linarith)))
        rw [sub_sub_cancel] at h2
        linarith [h3.1, h4.2]
    have hdiff : |P.S v - P.S z| ≤ B * |v - z| := by
      rw [P.S_sub hz.2 hv.2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := v) (C := B)
        (f := P.φ) (fun t ht => hB t (by
          have := uIoc_subset_uIcc ht
          exact ⟨(le_min hz.1 hv.1).trans this.1, this.2.trans (max_le hz.2 hv.2)⟩))
      simpa using this
    calc s * P.S v ≤ s * P.S v - s * P.S z := by linarith
      _ ≤ |s * P.S v - s * P.S z| := le_abs_self _
      _ = |P.S v - P.S z| := by rw [← mul_sub, abs_mul, hsabs, one_mul]
      _ ≤ B * |v - z| := hdiff
      _ ≤ B * L := mul_le_mul_of_nonneg_left hzL hB0
  intro v hv
  have h1 := key 1 (Or.inl rfl) v hv
  have h2 := key (-1) (Or.inr rfl) v hv
  rw [abs_le]; constructor <;> linarith

lemma S_growth {x y k e : ℝ} (hxy : x ≤ y) (hy : y ≤ 1)
    (h : ∀ z ∈ Ioo x y, k * e ≤ P.φ z) : k * e * (y - x) ≤ P.S y - P.S x := by
  rw [P.S_sub (hxy.trans hy) hy]
  have := intervalIntegral.integral_mono_on_of_le_Ioo hxy intervalIntegrable_const
    (P.φ_intervalIntegrable (hxy.trans hy) hy) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- Lower bound on `u` at `r` from the values just above `r`, if `S r ≥ 0`. -/
lemma u_lower_right {c k η r T : ℝ} (hc0 : 0 < c) (hc : ∀ t ∈ Icc M.a 1, c ≤ M.f t / M.m)
    (hk : 0 < k) (hη : 0 < η) (hra : M.a ≤ r) (hr1 : r + η ≤ 1)
    (hφ : ∀ v ∈ Ioo r (r + η), ∀ e, 0 ≤ e → P.u v ≤ T - e → k * e ≤ P.φ v)
    (hSr : 0 ≤ P.S r) (hS : P.S (r + η) < k * c * η ^ 2 / 4) : T ≤ P.u r := by
  by_contra hcon
  push Not at hcon
  have := runaway_quant (L := η) (T := T) hη hk hc0 (U := fun x => P.u (r + x))
    (S := fun x => P.S (r + x))
    (P.u_cont.comp (continuous_const_add _).continuousOn (fun x hx => by
        have := hx.2; simp only [mem_Iic]; linarith))
    (fun x y e hx hxy hy he hz => by
      have := P.S_growth (x := r + x) (y := r + y) (k := k) (e := e) (by linarith) (by linarith)
        (fun z hz' => hφ z ⟨by linarith [hz'.1], by linarith [hz'.2]⟩ e he (by
          have := hz (z - r) ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
          rwa [add_sub_cancel] at this))
      calc k * e * (y - x) = k * e * (r + y - (r + x)) := by ring
        _ ≤ _ := this)
    (fun x y hx hxy hy hz => by
      have := P.slope_signed_quant (Or.inl rfl) hc (x := r + x) (y := r + y) (by linarith)
        (by linarith) (by linarith) (fun z hz' => by
          have := hz (z - r) ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
          rw [add_sub_cancel] at this; linarith)
      have e : r + y - (r + x) = y - x := by ring
      rw [e] at this; linarith)
    (by simpa using hSr) (by simpa using hcon)
  linarith

/-- Lower bound on `u` at `r` from the values just below `r`, if `S r ≤ 0`. -/
lemma u_lower_left {c k η r T : ℝ} (hc0 : 0 < c) (hc : ∀ t ∈ Icc M.a 1, c ≤ M.f t / M.m)
    (hk : 0 < k) (hη : 0 < η) (hra : M.a ≤ r - η) (hr1 : r ≤ 1)
    (hφ : ∀ v ∈ Ioo (r - η) r, ∀ e, 0 ≤ e → P.u v ≤ T - e → k * e ≤ P.φ v)
    (hSr : P.S r ≤ 0) (hS : -P.S (r - η) < k * c * η ^ 2 / 4) : T ≤ P.u r := by
  by_contra hcon
  push Not at hcon
  have := runaway_quant (L := η) (T := T) hη hk hc0 (U := fun x => P.u (r - x))
    (S := fun x => -P.S (r - x))
    (P.u_cont.comp (continuous_sub_left _).continuousOn (fun x hx => by
        have := hx.1; simp only [mem_Iic]; linarith))
    (fun x y e hx hxy hy he hz => by
      have := P.S_growth (x := r - y) (y := r - x) (k := k) (e := e) (by linarith) (by linarith)
        (fun z hz' => hφ z ⟨by linarith [hz'.1], by linarith [hz'.2]⟩ e he (by
          have := hz (r - z) ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
          rwa [sub_sub_cancel] at this))
      calc k * e * (y - x) = k * e * (r - x - (r - y)) := by ring
        _ ≤ _ := by linarith)
    (fun x y hx hxy hy hz => by
      have := P.slope_signed_quant (Or.inr rfl) hc (x := r - y) (y := r - x) (by linarith)
        (by linarith) (by linarith) (fun z hz' => by
          have := hz (r - z) ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
          rw [sub_sub_cancel] at this; linarith)
      have e : r - x - (r - y) = y - x := by ring
      rw [e] at this; linarith)
    (by simpa using hSr) (by simpa using hcon)
  linarith

/-! ### First-order expansion of the winning-probability advantage -/

end Pert

/-- The first-order change in the winning probability of seller `0`, given `u = 0`. -/
noncomputable def drive (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (lam : Lottery)
    (v : ℝ) : ℝ := lAlloc M lam M.A v - resCDF κ v * M.A v ^ (M.n - 1)

/-- The rate at which extra traffic lowers the relative winning probability at seller `0`. -/
noncomputable def rateK (M : Market) (v : ℝ) : ℝ :=
  ((M.n : ℝ) - 1) * ((M.m : ℝ) / ((M.m : ℝ) - 1)) * M.A v ^ (M.n - 2)

lemma A_mono (M : Market) : MonotoneOn M.A (Iic 1) := by
  intro x hx y hy hxy
  unfold Market.A
  have := M.F_monotoneOn_Iic hx hy hxy
  have : (1 - M.F y) / M.m ≤ (1 - M.F x) / M.m :=
    div_le_div_of_nonneg_right (by linarith) M.m_pos_real.le
  linarith

lemma rateK_pos (M : Market) {v : ℝ} (hv : v ≤ 1) : 0 < rateK M v := by
  have := M.n_sub_one_pos_real; have := M.m_pos_real; have := M.m_sub_one_pos_real
  have := M.A_pos hv
  unfold rateK; positivity

namespace Pert

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ)

set_option maxHeartbeats 800000 in
lemma φ_expand {C₁ v : ℝ} (hv : v ≤ 1) (hu : |P.u v| ≤ C₁ * δ)
    (hX : |P.X v - lAlloc M lam M.A v| ≤ ((M.n : ℝ) - 1) * (C₁ * δ)) :
    |P.φ v - (δ * drive M κ lam v - rateK M v * resCDF κ v * P.u v)| ≤
      (4 * ((M.n : ℝ) - 1) ^ 2 * C₁ ^ 2 + 2 * ((M.n : ℝ) - 1) * C₁) * (δ : ℝ) ^ 2 := by
  have hn1 := M.n_sub_one_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hm : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
  have hA := M.A_mem_Icc hv
  have hH0 := resCDF_nonneg κ v
  have hH1 := resCDF_le_one κ v
  have hcast := cast_n_sub_one M
  have hsub : M.n - 1 - 1 = M.n - 2 := by omega
  set N := M.n - 1 with hNdef
  set H := resCDF κ v
  set U := P.u v
  set A := M.A v
  have hU2 : U ^ 2 ≤ C₁ ^ 2 * (δ : ℝ) ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have e1 := pow_expand N hA (P.F1_mem hv)
  have e2 := pow_expand N hA (P.Fr_mem hv)
  have hl := pow_expand 1 hA hA
  have d1 : P.F1 v - A = -U := by rw [P.F1_eq]; ring
  have d2 : P.Fr v - A = U / ((M.m : ℝ) - 1) := by rw [P.Fr_eq]; ring
  have d2' : (U / ((M.m : ℝ) - 1)) ^ 2 ≤ U ^ 2 := by
    rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
  rw [d1, hcast, hsub] at e1
  rw [d2, hcast, hsub] at e2
  have hApow : A ^ (M.n - 2) ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hA.1 _, pow_le_one₀ hA.1 hA.2⟩
  set a1 := P.F1 v ^ N - A ^ N - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * -U
  set a2 := P.Fr v ^ N - A ^ N - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * (U / ((M.m : ℝ) - 1))
  set E := P.X v - lAlloc M lam M.A v
  have hid : P.φ v - (δ * drive M κ lam v - rateK M v * H * U) =
      H * (a1 - a2) + δ * E - δ * H * a1 + δ * H * (((M.n : ℝ) - 1) * A ^ (M.n - 2) * U) := by
    rw [P.φ_eq]
    unfold drive rateK
    simp only [a1, a2, E]
    change H * (P.F1 v ^ N - P.Fr v ^ N) + δ * (P.X v - H * P.F1 v ^ N) - _ = _
    field_simp
    ring
  rw [hid]
  have hq : ((M.n : ℝ) - 1) ^ 2 * (-U) ^ 2 ≤ ((M.n : ℝ) - 1) ^ 2 * (C₁ ^ 2 * (δ : ℝ) ^ 2) := by
    rw [neg_sq]; exact mul_le_mul_of_nonneg_left hU2 (sq_nonneg _)
  have hq2 : ((M.n : ℝ) - 1) ^ 2 * (U / ((M.m : ℝ) - 1)) ^ 2 ≤
      ((M.n : ℝ) - 1) ^ 2 * (C₁ ^ 2 * (δ : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (d2'.trans hU2) (sq_nonneg _)
  set q := ((M.n : ℝ) - 1) ^ 2 * (C₁ ^ 2 * (δ : ℝ) ^ 2) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have b1 : |a1| ≤ q := e1.trans hq
  have b2 : |a2| ≤ q := e2.trans hq2
  have t1 : |H * (a1 - a2)| ≤ 2 * q := by
    rw [abs_mul, abs_of_nonneg hH0]
    have h1 := abs_sub a1 a2
    calc H * |a1 - a2| ≤ 1 * (2 * q) :=
          mul_le_mul hH1 (by linarith) (abs_nonneg _) zero_le_one
      _ = 2 * q := one_mul _
  have t2 : |(δ : ℝ) * E| ≤ ((M.n : ℝ) - 1) * C₁ * (δ : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hδ0]
    calc (δ : ℝ) * |E| ≤ δ * (((M.n : ℝ) - 1) * (C₁ * δ)) := mul_le_mul_of_nonneg_left hX hδ0
      _ = _ := by ring
  have t3 : |(δ : ℝ) * H * a1| ≤ q := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hδ0 hH0)]
    have h1 : (δ : ℝ) * H ≤ 1 * 1 := mul_le_mul hδ1 hH1 hH0 zero_le_one
    calc (δ : ℝ) * H * |a1| ≤ 1 * 1 * q := mul_le_mul h1 b1 (abs_nonneg _) (by norm_num)
      _ = q := by ring
  have t4 : |(δ : ℝ) * H * (((M.n : ℝ) - 1) * A ^ (M.n - 2) * U)| ≤
      ((M.n : ℝ) - 1) * C₁ * (δ : ℝ) ^ 2 := by
    rw [abs_mul (δ * H) _, abs_mul _ U, abs_of_nonneg (mul_nonneg hδ0 hH0),
      abs_of_nonneg (mul_nonneg hn1.le hApow.1)]
    have h1 : ((M.n : ℝ) - 1) * A ^ (M.n - 2) * |U| ≤ ((M.n : ℝ) - 1) * 1 * (C₁ * δ) := by
      gcongr; exact hApow.2
    have h0 : 0 ≤ ((M.n : ℝ) - 1) * A ^ (M.n - 2) * |U| :=
      mul_nonneg (mul_nonneg hn1.le hApow.1) (abs_nonneg _)
    calc (δ : ℝ) * H * (((M.n : ℝ) - 1) * A ^ (M.n - 2) * |U|)
        ≤ δ * 1 * (((M.n : ℝ) - 1) * 1 * (C₁ * δ)) := by gcongr
      _ = _ := by ring
  have h5 := abs_add_le (H * (a1 - a2) + δ * E - δ * H * a1)
    (δ * H * (((M.n : ℝ) - 1) * A ^ (M.n - 2) * U))
  have h6 := abs_sub (H * (a1 - a2) + δ * E) (δ * H * a1)
  have h7 := abs_add_le (H * (a1 - a2)) (δ * E)
  have : (4 * ((M.n : ℝ) - 1) ^ 2 * C₁ ^ 2 + 2 * ((M.n : ℝ) - 1) * C₁) * (δ : ℝ) ^ 2 =
      4 * q + 2 * (((M.n : ℝ) - 1) * C₁ * (δ : ℝ) ^ 2) := by rw [hqdef]; ring
  rw [this]
  linarith

end Pert

end CompetingLotteries

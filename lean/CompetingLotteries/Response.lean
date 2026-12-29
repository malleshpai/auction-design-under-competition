import CompetingLotteries.Revenue

/-!
# Uniform bounds on the response to a small change

`Resp M κ lam` collects a base point `b` and a constant `C₁` such that in every continuation the
extra traffic is at most `C₁ δ` on `[b, 1]`, and nobody sells below `b`. We construct it in two
cases: some reserve in the support of `H` is below `a` (`respOfLow`), or `λ` puts mass only where
`H` does (`respOfDominated`).
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-- A uniform bound on the extra traffic, linear in the size of the change. -/
structure Resp (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) (lam : Lottery) where
  b : ℝ
  C₁ : ℝ
  hb0 : 0 ≤ b
  hb1 : b ≤ 1
  hC₁ : 0 ≤ C₁
  hbelow : ∀ v < b, resCDF κ v = 0
  hlam : ∀ᵐ mech ∂(lam : Measure HierarchicalMech), b ≤ mech.r
  hu : ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), ∀ v ∈ Icc b 1, |P.u v| ≤ C₁ * δ

lemma lAlloc_eq_zero_of_lt (M : Market) (lam : Lottery) {b v : ℝ} (F : ℝ → ℝ)
    (hlam : ∀ᵐ mech ∂(lam : Measure HierarchicalMech), b ≤ mech.r) (hv : v < b) :
    lAlloc M lam F v = 0 := by
  unfold lAlloc
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
  filter_upwards [hlam] with mech h
  exact alloc_below_r M mech F (hv.trans_le h)

lemma lAlloc_le_res (M : Market) (lam : Lottery) {F : ℝ → ℝ} (hF : MonotoneOn F (Iic 1))
    (hF' : ∀ v ≤ 1, F v ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : v ≤ 1) :
    lAlloc M lam F v ≤ (lam : Measure HierarchicalMech).real {mech | mech.r ≤ v} := by
  have hm : MeasurableSet {mech : HierarchicalMech | mech.r ≤ v} :=
    measurableSet_le measurable_r measurable_const
  have h1 : (lam : Measure HierarchicalMech).real {mech | mech.r ≤ v} =
      ∫ mech, ({mech : HierarchicalMech | mech.r ≤ v}).indicator (fun _ => (1 : ℝ)) mech
        ∂(lam : Measure HierarchicalMech) := by
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
  rw [h1]
  unfold lAlloc
  refine integral_mono (integrable_alloc M lam F hF (fun x hx => (hF' x hx).1)
    (fun x hx => (hF' x hx).2) hv) ((integrable_const (1 : ℝ)).indicator hm) fun mech => ?_
  by_cases h : mech.r ≤ v
  · rw [indicator_of_mem (by exact h)]
    exact alloc_le_one M mech F (fun x hx => (hF' x hx).1) (fun x hx => (hF' x hx).2) hv
  · rw [indicator_of_notMem (by exact h), alloc_below_r M mech F (not_le.mp h)]

lemma Pert.φ_eq_zero {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
    {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ) {b v : ℝ} (hb : ∀ v < b, resCDF κ v = 0)
    (hlam : ∀ᵐ mech ∂(lam : Measure HierarchicalMech), b ≤ mech.r) (hv : v < b) : P.φ v = 0 := by
  rw [P.φ_eq, hb v hv]
  unfold Pert.X
  rw [lAlloc_eq_zero_of_lt M lam _ hlam hv]; ring

lemma Pert.S_eq_zero {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
    {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ) {b v : ℝ} (hb : ∀ v < b, resCDF κ v = 0)
    (hlam : ∀ᵐ mech ∂(lam : Measure HierarchicalMech), b ≤ mech.r) (hv0 : 0 ≤ v) (hv : v ≤ b) :
    P.S v = 0 := by
  unfold Pert.S
  rw [intervalIntegral.integral_congr_ae (g := fun _ => 0), intervalIntegral.integral_zero]
  have hae : ∀ᵐ y : ℝ, y ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hae] with t ht hmem
  rw [uIoc_of_le hv0] at hmem
  exact P.φ_eq_zero hb hlam (lt_of_le_of_ne (hmem.2.trans hv) ht)

/-- Case II: `λ` puts mass only where `H` does. -/
noncomputable def respOfDominated (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))
    (lam : Lottery) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ v ≤ 1, (lam : Measure HierarchicalMech).real {mech | mech.r ≤ v} ≤ C * resCDF κ v)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hbelow : ∀ v < b, resCDF κ v = 0)
    (habove : ∀ v, b < v → 0 < resCDF κ v) : Resp M κ lam := by
  have hlam : ∀ᵐ mech ∂(lam : Measure HierarchicalMech), b ≤ mech.r := by
    rw [ae_iff]
    have hsub : {mech : HierarchicalMech | ¬ b ≤ mech.r} ⊆
        ⋃ k : ℕ, {mech : HierarchicalMech | mech.r ≤ b - 1 / ((k : ℝ) + 1)} := by
      intro mech hm
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hm))
      exact mem_iUnion.mpr ⟨k, by simp only [mem_ofPred_eq]; linarith⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have h1 := h (b - 1 / ((k : ℝ) + 1)) (by linarith)
    rw [hbelow _ (by linarith), mul_zero] at h1
    exact (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm h1 measureReal_nonneg)
  have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ (M.n - 1 - 1) := by positivity
  refine ⟨b, C / (1 / 2 : ℝ) ^ (M.n - 1 - 1), hb0, hb1, by positivity, hbelow, hlam, ?_⟩
  intro δ P
  refine P.u_bound hC (fun v hv => habove v hv.1) (fun v hv => ?_) ?_ ?_
  · exact (lAlloc_le_res M lam P.F1_mono (fun x hx => P.F1_mem hx) hv.2).trans (h v hv.2)
  · have e : (1 / 2 : ℝ) ^ (M.n - 1 - 1) * (C / (1 / 2 : ℝ) ^ (M.n - 1 - 1) * δ) = δ * C := by
      field_simp
    rw [e]
  · intro s _ _ hS
    rw [P.S_eq_zero hbelow hlam hb0 le_rfl, mul_zero] at hS
    exact lt_irrefl _ hS

lemma integral_resCDF_pos (κ : ProbabilityMeasure (Icc (0 : ℝ) 1)) {a v₀ : ℝ} (hv0 : 0 ≤ v₀)
    (hva : v₀ < a) (hH : 0 < resCDF κ v₀) : 0 < ∫ t in (0 : ℝ)..a, resCDF κ t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (resCDF_intervalIntegrable κ 0 v₀) (resCDF_intervalIntegrable κ v₀ a)
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..v₀, resCDF κ t :=
    intervalIntegral.integral_nonneg hv0 fun t _ => resCDF_nonneg κ t
  have h3 := intervalIntegral.intervalIntegral_pos_of_pos_on (resCDF_intervalIntegrable κ v₀ a)
    (fun t ht => hH.trans_le (resCDF_mono κ ht.1.le)) hva
  linarith

/-- Case I: some reserve below `a` is drawn with positive probability. Then `λ` is arbitrary. -/
noncomputable def respOfLow (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))
    (lam : Lottery) {v₀ : ℝ} (hv0 : 0 ≤ v₀) (hva : v₀ < M.a) (hH : 0 < resCDF κ v₀) :
    Resp M κ lam := by
  have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ (M.n - 1 - 1) := by positivity
  have hI := integral_resCDF_pos κ hv0 hva hH
  have hHa : 0 < resCDF κ M.a := hH.trans_le (resCDF_mono κ hva.le)
  have hC : 1 ≤ 1 / resCDF κ M.a := (one_le_div hHa).mpr (resCDF_le_one κ _)
  set k : ℝ := (1 / 2 : ℝ) ^ (M.n - 1 - 1) with hkdef
  set I : ℝ := ∫ t in (0 : ℝ)..M.a, resCDF κ t with hIdef
  set C₁ : ℝ := 1 / resCDF κ M.a / k + 1 / (k * I) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨0, C₁, le_rfl, zero_le_one, hC₁0, fun v hv => ?_,
    Eventually.of_forall fun mech => mech.hr0, ?_⟩
  · unfold resCDF
    have : {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ v} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hv.trans_le r.2.1
    rw [this, measureReal_empty]
  intro δ P
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have hT0 : 0 ≤ C₁ * δ := mul_nonneg hC₁0 hδ0
  have hab : ∀ v ∈ Icc M.a 1, |P.u v| ≤ C₁ * δ := by
    refine P.u_bound hC (fun v hv => hHa.trans_le (resCDF_mono κ hv.1.le)) (fun v hv => ?_) ?_ ?_
    · refine (P.X_le_one hv.2).trans ?_
      rw [div_mul_eq_mul_div, one_mul]
      exact (one_le_div hHa).mpr (resCDF_mono κ hv.1.le)
    · have h1 : (1 / resCDF κ M.a / k) * δ ≤ C₁ * δ :=
        mul_le_mul_of_nonneg_right (by rw [hC₁]; linarith [show 0 ≤ 1 / (k * I) by positivity]) hδ0
      calc (δ : ℝ) * (1 / resCDF κ M.a) = k * ((1 / resCDF κ M.a / k) * δ) := by field_simp
        _ ≤ k * (C₁ * δ) := mul_le_mul_of_nonneg_left h1 hk.le
    · intro s hs hu hS
      have ha1 := M.ha1.le
      -- pointwise bound of the advantage below `a`
      have hpt : ∀ t ∈ Icc (0 : ℝ) M.a, s * P.φ t ≤ δ - k * (s * P.u M.a) * resCDF κ t := by
        intro t ht
        have ht1 : t ≤ 1 := ht.2.trans ha1
        have hF1 := P.F1_mem ht1
        have hFr := P.Fr_mem ht1
        have hut := P.u_below ht.2
        have hF1e : P.F1 t = M.A t - P.u M.a := by rw [P.F1_eq, hut]
        have hFre : P.Fr t = M.A t + P.u M.a / ((M.m : ℝ) - 1) := by rw [P.Fr_eq, hut]
        have hA := A_ge_half M ht1
        have hsu : 0 < s * P.u M.a := hT0.trans_lt hu
        have hX0 := P.X_nonneg ht1
        have hX1 := P.X_le_one ht1
        have hH0 := resCDF_nonneg κ t
        have hH1 := resCDF_le_one κ t
        have hp0 : 0 ≤ P.F1 t ^ (M.n - 1) := pow_nonneg hF1.1 _
        have hp1 : P.F1 t ^ (M.n - 1) ≤ 1 := pow_le_one₀ hF1.1 hF1.2
        have hXs : s * (P.X t - resCDF κ t * P.F1 t ^ (M.n - 1)) ≤ 1 := by
          have h1 : 0 ≤ resCDF κ t * P.F1 t ^ (M.n - 1) := mul_nonneg hH0 hp0
          have h2 : resCDF κ t * P.F1 t ^ (M.n - 1) ≤ 1 := (mul_le_of_le_one_left hp0 hH1).trans hp1
          rcases hs with rfl | rfl <;> linarith
        have hgap : k * (s * P.u M.a) ≤ s * (P.Fr t ^ (M.n - 1) - P.F1 t ^ (M.n - 1)) := by
          have hm1 := M.m_sub_one_pos_real
          rcases hs with rfl | rfl
          · have hu' : 0 < P.u M.a := by linarith
            have hq : 0 ≤ P.u M.a / ((M.m : ℝ) - 1) := by positivity
            have h := pow_gap (one_le_n_sub_one M) hF1.1 (by linarith : P.F1 t ≤ P.Fr t)
              (by linarith)
            have h' : k * P.u M.a ≤ k * (P.Fr t - P.F1 t) :=
              mul_le_mul_of_nonneg_left (by linarith) hk.le
            linarith
          · have hu' : P.u M.a < 0 := by linarith
            have hq : P.u M.a / ((M.m : ℝ) - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu'.le hm1.le
            have h := pow_gap (one_le_n_sub_one M) hFr.1 (by linarith : P.Fr t ≤ P.F1 t)
              (by linarith)
            have h' : k * (-P.u M.a) ≤ k * (P.F1 t - P.Fr t) :=
              mul_le_mul_of_nonneg_left (by linarith) hk.le
            linarith
        rw [P.φ_eq]
        have h1 := mul_le_mul_of_nonneg_left hgap hH0
        have h2 := mul_le_mul_of_nonneg_left hXs hδ0
        nlinarith
      have hint := intervalIntegral.integral_mono_on M.ha0
        ((P.φ_intervalIntegrable zero_le_one ha1).const_mul s)
        (intervalIntegrable_const.sub ((resCDF_intervalIntegrable κ 0 M.a).const_mul _)) hpt
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        intervalIntegrable_const ((resCDF_intervalIntegrable κ 0 M.a).const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
        sub_zero] at hint
      have hS' : s * P.S M.a ≤ M.a * δ - k * (s * P.u M.a) * I := hint
      have h1 : (1 / (k * I)) * δ ≤ C₁ * δ :=
        mul_le_mul_of_nonneg_right (by
          rw [hC₁]; linarith [show 0 ≤ 1 / resCDF κ M.a / k by positivity]) hδ0
      have h2 : (δ : ℝ) ≤ k * (s * P.u M.a) * I := by
        calc (δ : ℝ) = k * ((1 / (k * I)) * δ) * I := by field_simp
          _ ≤ k * (s * P.u M.a) * I :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk.le) hI.le
      nlinarith
  intro v hv
  rcases le_total v M.a with h | h
  · rw [P.u_below h]; exact hab M.a ⟨le_rfl, M.ha1.le⟩
  · exact hab v ⟨h, hv.2⟩

/-! ### Consequences -/

/-- `v f(v) - (1 - F(v)) / m`. -/
noncomputable def virt (M : Market) (v : ℝ) : ℝ := v * M.f v - (1 - M.A v)

namespace Resp

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  (R : Resp M κ lam)

include R

lemma drive_zero {v : ℝ} (hv : v < R.b) : drive M κ lam v = 0 := by
  unfold drive
  rw [lAlloc_eq_zero_of_lt M lam _ R.hlam hv, R.hbelow v hv]; ring

lemma Hu {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ) {v : ℝ} (hv : v ≤ 1) :
    resCDF κ v * |P.u v| ≤ R.C₁ * δ := by
  have h0 : 0 ≤ R.C₁ * δ := mul_nonneg R.hC₁ δ.2.1
  rcases lt_or_ge v R.b with h | h
  · rw [R.hbelow v h, zero_mul]; exact h0
  · exact (mul_le_of_le_one_left (abs_nonneg _) (resCDF_le_one κ v)).trans (R.hu δ P v ⟨h, hv⟩)

lemma φ_exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), ∀ v ≤ 1,
    |P.φ v - (δ * drive M κ lam v - rateK M v * resCDF κ v * P.u v)| ≤ C * (δ : ℝ) ^ 2 := by
  have hn1 := M.n_sub_one_pos_real
  have hC₁ := R.hC₁
  refine ⟨4 * ((M.n : ℝ) - 1) ^ 2 * R.C₁ ^ 2 + 2 * ((M.n : ℝ) - 1) * R.C₁, by positivity, ?_⟩
  intro δ P v hv
  rcases lt_or_ge v R.b with h | h
  · rw [P.φ_eq_zero R.hbelow R.hlam h, R.drive_zero h, R.hbelow v h]
    simp only [mul_zero, zero_mul, sub_self, abs_zero]
    positivity
  · refine P.φ_expand hv (R.hu δ P v ⟨h, hv⟩) ?_
    exact lAlloc_diff_le M lam R.hb1 (mul_nonneg hC₁ δ.2.1) P.F1_mono (A_mono M)
      (fun x hx => P.F1_mem hx) (fun x hx => M.A_mem_Icc hx) R.hlam
      (fun x hx => by
        have : P.F1 x - M.A x = -P.u x := by unfold Pert.u; ring
        rw [this, abs_neg]; exact R.hu δ P x hx) hv

omit R in
lemma abs_drive_le {v : ℝ} (hv : v ≤ 1) : |drive M κ lam v| ≤ 1 := by
  have hA : ∀ x ≤ 1, M.A x ∈ Icc (0 : ℝ) 1 := fun x hx => M.A_mem_Icc hx
  have h1 := lAlloc_nonneg M lam M.A (fun x hx => (hA x hx).1) hv
  have h2 := lAlloc_le_one M lam M.A (A_mono M) (fun x hx => (hA x hx).1)
    (fun x hx => (hA x hx).2) hv
  have hp0 : 0 ≤ M.A v ^ (M.n - 1) := pow_nonneg (hA v hv).1 _
  have h3 : 0 ≤ resCDF κ v * M.A v ^ (M.n - 1) := mul_nonneg (resCDF_nonneg κ v) hp0
  have h4 : resCDF κ v * M.A v ^ (M.n - 1) ≤ 1 :=
    (mul_le_of_le_one_left hp0 (resCDF_le_one κ v)).trans (pow_le_one₀ (hA v hv).1 (hA v hv).2)
  unfold drive
  rw [abs_le]; constructor <;> linarith

omit R in
lemma rateK_le {v : ℝ} (hv : v ≤ 1) : rateK M v ≤ 2 * ((M.n : ℝ) - 1) := by
  have hn1 := M.n_sub_one_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hm : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hA := M.A_mem_Icc hv
  have h1 : (M.m : ℝ) / ((M.m : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hm1]; linarith
  have h2 : M.A v ^ (M.n - 2) ≤ 1 := pow_le_one₀ hA.1 hA.2
  have h3 : 0 ≤ (M.m : ℝ) / ((M.m : ℝ) - 1) := by positivity
  have h4 : 0 ≤ M.A v ^ (M.n - 2) := pow_nonneg hA.1 _
  unfold rateK
  calc ((M.n : ℝ) - 1) * ((M.m : ℝ) / ((M.m : ℝ) - 1)) * M.A v ^ (M.n - 2)
      ≤ ((M.n : ℝ) - 1) * 2 * 1 := by gcongr
    _ = _ := by ring

lemma φ_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), ∀ v ≤ 1,
    |P.φ v| ≤ C * (δ : ℝ) := by
  obtain ⟨C, hC, h⟩ := R.φ_exp
  have hn1 := M.n_sub_one_pos_real
  have hC₁ := R.hC₁
  refine ⟨C + 1 + 2 * ((M.n : ℝ) - 1) * R.C₁, by positivity, fun δ P v hv => ?_⟩
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
  have h1 := h δ P v hv
  have h2 : |(δ : ℝ) * drive M κ lam v| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hδ0]; exact mul_le_of_le_one_right hδ0 (abs_drive_le hv)
  have h3 : |rateK M v * resCDF κ v * P.u v| ≤ 2 * ((M.n : ℝ) - 1) * (R.C₁ * δ) := by
    rw [mul_assoc, abs_mul, abs_of_pos (rateK_pos M hv), abs_mul, abs_of_nonneg (resCDF_nonneg κ v)]
    exact mul_le_mul (rateK_le hv) (R.Hu P hv)
      (mul_nonneg (resCDF_nonneg κ v) (abs_nonneg _)) (by positivity)
  have h4 : C * (δ : ℝ) ^ 2 ≤ C * δ := by
    refine mul_le_mul_of_nonneg_left ?_ hC; nlinarith
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma S_bd : ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ),
    (δ : ℝ) ≤ δ₀ → ∀ v ∈ Icc M.a 1, |P.S v| ≤ C * (δ : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := R.φ_bd
  obtain ⟨c, hc0, hc⟩ := exists_slope M
  have hC₁ := R.hC₁
  have ha := sub_pos.mpr M.ha1
  set l := (2 * R.C₁ + 1) / c with hl
  have hl0 : 0 < l := by positivity
  refine ⟨C * l, (1 - M.a) / (2 * l), by positivity, by positivity, fun δ P hδ v hv => ?_⟩
  have hv0 : 0 ≤ v := M.ha0.trans hv.1
  rcases δ.2.1.eq_or_lt with h0 | h0
  · have hz : P.S v = 0 := by
      unfold Pert.S
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_),
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hv0] at ht
      have := h δ P t (ht.2.trans hv.2)
      rw [← h0, mul_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    rw [hz, abs_zero]; positivity
  · have hb := P.S_bound (c := c) (T := R.C₁ * δ) (B := C * δ) (L := l * δ) hc (by positivity)
      (by
        have : c * (l * δ) = (2 * R.C₁ + 1) * δ := by rw [hl]; field_simp
        rw [this]; nlinarith)
      (by
        rw [le_div_iff₀ (by positivity)] at hδ
        linarith)
      (fun w hw hS => by
        have hbw : R.b ≤ w := by
          by_contra hcon
          exact hS (P.S_eq_zero R.hbelow R.hlam (M.ha0.trans hw.1) (not_le.mp hcon).le)
        exact R.hu δ P w ⟨hbw, hw.2⟩)
      (fun w hw => h δ P w hw.2) v hv
    calc |P.S v| ≤ C * δ * (l * δ) := hb
      _ = _ := by ring

end Resp

end CompetingLotteries

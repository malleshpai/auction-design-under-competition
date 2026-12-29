import CompetingLotteries.Response

/-!
# The first-order condition

`Resp.first_order`: if no change of the lottery in the direction `λ` is profitable, and the extra
traffic at reserve `r` is at least `δ z(r)` up to smaller terms, then
`E[r A(r)^(n-1) z(r)] + (1/m) ∫ D (v f - (1-F)/m) ≤ 0`, where `D` is the drive of `λ`.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

lemma one_div_m_le_half (M : Market) : 1 / (M.m : ℝ) ≤ 1 / 2 := by
  have hm : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  exact one_div_le_one_div_of_le two_pos hm

lemma virt_continuousOn (M : Market) : ContinuousOn (virt M) (Icc M.a 1) :=
  (continuousOn_id.mul M.hf_cont).sub
    (continuousOn_const.sub (M.A_continuousOn_Iic.mono Icc_subset_Iic_self))

lemma virt_intervalIntegrable (M : Market) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable (virt M) volume x y := by
  have hsub : uIcc x y ⊆ Iic 1 := fun t ht => ht.2.trans (max_le hx hy)
  exact ((M.f_intervalIntegrable hx hy).continuousOn_mul continuousOn_id).sub
    ((continuousOn_const.sub (M.A_continuousOn_Iic.mono hsub)).intervalIntegrable)

lemma virt_bd (M : Market) : ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ Icc (0 : ℝ) 1, |virt M v| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := M.f_bddAbove
  refine ⟨B + 1, by linarith, fun v hv => ?_⟩
  have h1 := M.f_nonneg_Iic hv.2
  have h2 := hB v hv.2
  have hA := M.A_mem_Icc hv.2
  have h3 : 0 ≤ v * M.f v := mul_nonneg hv.1 h1
  have h4 : v * M.f v ≤ B := (mul_le_of_le_one_left h1 hv.2).trans h2
  unfold virt; rw [abs_le]; constructor <;> linarith [hA.1, hA.2]

lemma jj_expand (M : Market) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |jj M v y - jj M v (M.A v) - ((M.n : ℝ) - 1) * M.A v ^ (M.n - 2) * virt M v * (y - M.A v)| ≤
      C * (y - M.A v) ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := M.f_bddAbove
  have hm1 := M.m_sub_one_pos_real
  have hn := M.n_pos_real
  refine ⟨(B + 1 + ((M.m : ℝ) - 1)) * ((M.n - 1 : ℕ) : ℝ) ^ 2 + ((M.m : ℝ) - 1) * (M.n : ℝ) ^ 2,
    by positivity, fun v hv y hy => ?_⟩
  have hA := M.A_mem_Icc hv.2
  have e1 := pow_expand (M.n - 1) hA hy
  have e2 := pow_expand M.n hA hy
  set d := y - M.A v
  set c0 := v * M.f v - (1 - M.F v) + ((M.m : ℝ) - 1) with hc0
  have h1 := M.f_nonneg_Iic hv.2
  have h2 := hB v hv.2
  have hF := M.F_mem_Icc_Iic hv.2
  have h3 : 0 ≤ v * M.f v := mul_nonneg hv.1 h1
  have h4 : v * M.f v ≤ B := (mul_le_of_le_one_left h1 hv.2).trans h2
  have hc : |c0| ≤ B + 1 + ((M.m : ℝ) - 1) := by
    rw [hc0, abs_le]; constructor <;> linarith [hF.1, hF.2]
  have hFA : M.F v = 1 - M.m * (1 - M.A v) := by
    have := M.m_pos_real.ne'
    unfold Market.A; field_simp; ring
  have hid : jj M v y - jj M v (M.A v) - ((M.n : ℝ) - 1) * M.A v ^ (M.n - 2) * virt M v * d =
      c0 * (y ^ (M.n - 1) - M.A v ^ (M.n - 1) -
        ((M.n - 1 : ℕ) : ℝ) * M.A v ^ (M.n - 1 - 1) * d) -
      ((M.m : ℝ) - 1) * (((M.n : ℝ) - 1) / M.n) *
        (y ^ M.n - M.A v ^ M.n - (M.n : ℝ) * M.A v ^ (M.n - 1) * d) := by
    obtain ⟨p, hp⟩ : ∃ p, M.n = p + 2 := ⟨M.n - 2, by have := M.hn; omega⟩
    have hp1 : M.n - 1 = p + 1 := by omega
    have hp2 : M.n - 2 = p := by omega
    have hp3 : M.n - 1 - 1 = p := by omega
    have hcast : (M.n : ℝ) = (p : ℝ) + 2 := by rw [hp]; push_cast; ring
    have hcp : ((p : ℝ) + 2) ≠ 0 := by positivity
    unfold jj virt
    rw [cast_n_sub_one, hp3, hp2, hp1, hc0, hFA, hcast, hp]
    simp only [d]
    field_simp
    ring
  have hq : |((M.m : ℝ) - 1) * (((M.n : ℝ) - 1) / M.n)| ≤ (M.m : ℝ) - 1 := by
    have h5 : ((M.n : ℝ) - 1) / M.n ≤ 1 := by rw [div_le_one hn]; linarith
    have h6 : 0 ≤ ((M.n : ℝ) - 1) / M.n := div_nonneg M.n_sub_one_pos_real.le hn.le
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hm1.le h5
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul hc e1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_); ring
  · refine (mul_le_mul hq e2 (abs_nonneg _) hm1.le).trans (le_of_eq ?_); ring

/-- `φ θ₀` is integrable on `[a, 1]`. -/
lemma Pert.φθ_intervalIntegrable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    {lam : Lottery} {δ : Icc (0 : ℝ) 1} (P : Pert M κ lam δ) :
    IntervalIntegrable (fun x => P.φ x * P.θ.θ 0 x) volume M.a 1 := by
  have ha1 := M.ha1.le
  have hφi := P.φ_intervalIntegrable ha1 le_rfl
  have hθf := P.θ.mul_f_intervalIntegrable 0 ha1 le_rfl
  have hf := M.f_intervalIntegrable ha1 le_rfl
  have hθm : AEStronglyMeasurable (P.θ.θ 0) (volume.restrict (Ioc M.a 1)) := by
    have h2 : AEStronglyMeasurable (fun x => P.θ.θ 0 x * M.f x / M.f x)
        (volume.restrict (Ioc M.a 1)) :=
      (hθf.1.aestronglyMeasurable.aemeasurable.div
        hf.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine h2.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx =>
      mul_div_cancel_right₀ _ (M.hf_pos x ⟨hx.1.le, hx.2⟩).ne'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha1] at hφi ⊢
  refine Integrable.mul_bdd (c := 1) hφi hθm ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun x hx => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (P.θ.hnonneg 0 x)]
  exact P.θ.le_one 0 ⟨hx.1.le, hx.2⟩

lemma ii_bdd_mul {f g : ℝ → ℝ} {C : ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hC : ∀ v ∈ Icc (0 : ℝ) 1, |f v| ≤ C) (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun v => f v * g v) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf hg ⊢
  refine Integrable.bdd_mul (c := C) hg hf.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun v hv => hC v ⟨hv.1.le, hv.2⟩

lemma integral_abs_le_of_pt {f g : ℝ → ℝ} {C : ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : ∀ v ∈ Icc (0 : ℝ) 1, |f v - g v| ≤ C) :
    |(∫ v in (0 : ℝ)..1, f v) - ∫ v in (0 : ℝ)..1, g v| ≤ C := by
  rw [← intervalIntegral.integral_sub hf hg]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun v => f v - g v) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht; exact h t ⟨ht.1.le, ht.2⟩)
  simpa using this

lemma drive_intervalIntegrable (M : Market) (κ : ProbabilityMeasure (Icc (0 : ℝ) 1))
    (lam : Lottery) {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    IntervalIntegrable (drive M κ lam) volume x y :=
  (lAlloc_intervalIntegrable M lam M.A (A_mono M) (fun _ h => (M.A_mem_Icc h).1)
    (fun _ h => (M.A_mem_Icc h).2) hx hy).sub
    (rrAlloc_intervalIntegrable M κ M.A_continuousOn_Iic hx hy)

namespace Resp

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  (R : Resp M κ lam)

include R

lemma ae_b_le : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), R.b ≤ (r : ℝ) := by
  filter_upwards [ae_resCDF_pos κ] with r hr
  by_contra h
  rw [R.hbelow r (not_le.mp h)] at hr
  exact lt_irrefl _ hr

/-- Expansion of the average of `Jr` over the reserve. -/
lemma avg_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ),
    (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * P.u r ∂(κ : Measure (Icc (0 : ℝ) 1))) +
      (δ / M.m) * (∫ v in (0 : ℝ)..1, drive M κ lam v * virt M v) -
      (1 / M.m) * (∫ v in (0 : ℝ)..1, virt M v * P.φ v) - C * (δ : ℝ) ^ 2 ≤
    (∫ r : Icc (0 : ℝ) 1, Jr M P.Fr (r : ℝ) ∂(κ : Measure (Icc (0 : ℝ) 1))) -
      ∫ r : Icc (0 : ℝ) 1, Jr M M.A (r : ℝ) ∂(κ : Measure (Icc (0 : ℝ) 1)) := by
  obtain ⟨Cj, hCj, hj⟩ := jj_expand M
  obtain ⟨Cφ, hCφ, hφ⟩ := R.φ_exp
  obtain ⟨B, hB0, hB⟩ := virt_bd M
  have hC₁ := R.hC₁
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hm2 : (1 : ℝ) ≤ (M.m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
    linarith
  have hn := M.n_pos_real
  refine ⟨Cj * R.C₁ ^ 2 + B * Cφ + (M.m : ℝ) * M.n * R.C₁ ^ 2, by positivity, fun δ P => ?_⟩
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  set μ := (κ : Measure (Icc (0 : ℝ) 1))
  have hAc : ContinuousOn M.A (Icc 0 1) := M.A_continuousOn_Iic.mono Icc_subset_Iic_self
  have hFc : ContinuousOn P.Fr (Icc 0 1) := P.Fr_cont.mono Icc_subset_Iic_self
  have huc : ContinuousOn P.u (Icc 0 1) := P.u_cont.mono Icc_subset_Iic_self
  have hj1 := jj_intervalIntegrable M P.Fr_cont zero_le_one le_rfl
  have hj2 := jj_intervalIntegrable M M.A_continuousOn_Iic zero_le_one le_rfl
  -- split the average
  have hi1 := integrable_of_continuousOn κ (continuousOn_tail hj1)
  have hi2 := integrable_of_continuousOn κ (continuousOn_tail hj2)
  have hi3 : Integrable (fun r : Icc (0 : ℝ) 1 => (r : ℝ) * P.Fr r ^ M.n) μ :=
    integrable_of_continuousOn κ (g := fun r => r * P.Fr r ^ M.n) (continuousOn_id.mul (hFc.pow _))
  have hi4 : Integrable (fun r : Icc (0 : ℝ) 1 => (r : ℝ) * M.A r ^ M.n) μ :=
    integrable_of_continuousOn κ (g := fun r => r * M.A r ^ M.n) (continuousOn_id.mul (hAc.pow _))
  have hiu : Integrable (fun r : Icc (0 : ℝ) 1 => (r : ℝ) * M.A r ^ (M.n - 1) * P.u r) μ :=
    integrable_of_continuousOn κ (g := fun r => r * M.A r ^ (M.n - 1) * P.u r)
      ((continuousOn_id.mul (hAc.pow _)).mul huc)
  have hsplit : (∫ r : Icc (0 : ℝ) 1, Jr M P.Fr (r : ℝ) ∂μ) - ∫ r : Icc (0 : ℝ) 1, Jr M M.A r ∂μ =
      ((∫ v in (0 : ℝ)..1, resCDF κ v * jj M v (P.Fr v)) -
        ∫ v in (0 : ℝ)..1, resCDF κ v * jj M v (M.A v)) +
      ∫ r : Icc (0 : ℝ) 1, ((M.m : ℝ) - 1) / M.n * ((r : ℝ) * P.Fr r ^ M.n - r * M.A r ^ M.n) ∂μ := by
    have e1 := integral_add (hi1.sub hi2) ((hi3.sub hi4).const_mul (((M.m : ℝ) - 1) / M.n))
    have e2 := integral_sub hi1 hi2
    simp only [Pi.sub_apply] at e1
    rw [← avg_tail κ hj1, ← avg_tail κ hj2, ← e2, ← e1,
      ← integral_sub (integrable_of_continuousOn κ (Jr_continuousOn M P.Fr_cont))
        (integrable_of_continuousOn κ (Jr_continuousOn M M.A_continuousOn_Iic))]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [Jr]; ring
  -- first part
  have hH1 : ∀ v ∈ Icc (0 : ℝ) 1, |resCDF κ v| ≤ 1 := fun v _ => by
    rw [abs_of_nonneg (resCDF_nonneg κ v)]; exact resCDF_le_one κ v
  have hHi := resCDF_intervalIntegrable κ 0 1
  have hk1 := ii_bdd_mul hHi hH1 hj1
  have hk2 := ii_bdd_mul hHi hH1 hj2
  have hv1 := virt_intervalIntegrable M zero_le_one le_rfl
  have hk3 := ii_bdd_mul (drive_intervalIntegrable M κ lam zero_le_one le_rfl)
    (fun v hv => abs_drive_le hv.2) hv1
  have hk4 : IntervalIntegrable (fun v => virt M v * P.φ v) volume 0 1 := by
    obtain ⟨C, _, hb⟩ := R.φ_bd
    exact (ii_bdd_mul (P.φ_intervalIntegrable zero_le_one le_rfl)
      (fun v hv => hb δ P v hv.2) hv1).congr fun v _ => by ring
  have hfirst := integral_abs_le_of_pt (C := (Cj * R.C₁ ^ 2 + B * Cφ) * (δ : ℝ) ^ 2)
    (hk1.sub hk2) ((hk3.const_mul (δ / M.m : ℝ)).sub (hk4.const_mul (1 / M.m : ℝ))) (fun v hv => by
      have hH0 := resCDF_nonneg κ v
      have hHle := resCDF_le_one κ v
      have hy : P.Fr v - M.A v = P.u v / ((M.m : ℝ) - 1) := by rw [P.Fr_eq]; ring
      have h1 := hj v hv (P.Fr v) (P.Fr_mem hv.2)
      rw [hy] at h1
      have h2 := hφ δ P v hv.2
      have h3 := hB v hv
      set E := jj M v (P.Fr v) - jj M v (M.A v) -
        ((M.n : ℝ) - 1) * M.A v ^ (M.n - 2) * virt M v * (P.u v / ((M.m : ℝ) - 1))
      set E' := P.φ v - (δ * drive M κ lam v - rateK M v * resCDF κ v * P.u v)
      have hid : resCDF κ v * jj M v (P.Fr v) - resCDF κ v * jj M v (M.A v) -
          (δ / M.m * (drive M κ lam v * virt M v) - 1 / M.m * (virt M v * P.φ v)) =
          resCDF κ v * E + 1 / M.m * (virt M v * E') := by
        simp only [E, E', rateK]; field_simp; ring
      rw [hid]
      have h5 : |resCDF κ v * E| ≤ Cj * R.C₁ ^ 2 * (δ : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hH0]
        have h6 : resCDF κ v * (P.u v / ((M.m : ℝ) - 1)) ^ 2 ≤ (R.C₁ * δ) ^ 2 := by
          rcases lt_or_ge v R.b with h | h
          · rw [R.hbelow v h, zero_mul]; positivity
          · have h7 := R.hu δ P v ⟨h, hv.2⟩
            have h8 : |P.u v / ((M.m : ℝ) - 1)| ≤ R.C₁ * δ := by
              rw [abs_div, abs_of_pos hm1]
              exact (div_le_self (abs_nonneg _) hm2).trans h7
            exact (mul_le_of_le_one_left (sq_nonneg _) hHle).trans
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h8 2)
        calc resCDF κ v * |E| ≤ resCDF κ v * (Cj * (P.u v / ((M.m : ℝ) - 1)) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hH0
          _ = Cj * (resCDF κ v * (P.u v / ((M.m : ℝ) - 1)) ^ 2) := by ring
          _ ≤ Cj * (R.C₁ * δ) ^ 2 := mul_le_mul_of_nonneg_left h6 hCj
          _ = _ := by ring
      have h9 : |1 / (M.m : ℝ) * (virt M v * E')| ≤ B * Cφ * (δ : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (M.m : ℝ))]
        have h10 : 1 / (M.m : ℝ) ≤ 1 := by rw [div_le_one hm]; linarith
        calc 1 / (M.m : ℝ) * (|virt M v| * |E'|) ≤ |virt M v| * |E'| :=
              mul_le_of_le_one_left (by positivity) h10
          _ ≤ B * (Cφ * (δ : ℝ) ^ 2) := mul_le_mul h3 h2 (abs_nonneg _) hB0
          _ = _ := by ring
      calc |resCDF κ v * E + 1 / M.m * (virt M v * E')| ≤ _ := abs_add_le _ _
        _ ≤ Cj * R.C₁ ^ 2 * (δ : ℝ) ^ 2 + B * Cφ * (δ : ℝ) ^ 2 := add_le_add h5 h9
        _ = _ := by ring)
  rw [intervalIntegral.integral_sub hk1 hk2, intervalIntegral.integral_sub (hk3.const_mul _)
    (hk4.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    at hfirst
  -- second part
  have hsecond : (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * P.u r ∂μ) -
      (M.m : ℝ) * M.n * R.C₁ ^ 2 * (δ : ℝ) ^ 2 ≤
      ∫ r : Icc (0 : ℝ) 1, ((M.m : ℝ) - 1) / M.n * ((r : ℝ) * P.Fr r ^ M.n - r * M.A r ^ M.n) ∂μ := by
    have hconst : ∫ _r : Icc (0 : ℝ) 1, (M.m : ℝ) * M.n * R.C₁ ^ 2 * (δ : ℝ) ^ 2 ∂μ =
        (M.m : ℝ) * M.n * R.C₁ ^ 2 * (δ : ℝ) ^ 2 := by simp [μ]
    rw [← hconst, ← integral_sub hiu (integrable_const _)]
    refine integral_mono_ae (hiu.sub (integrable_const _)) ((hi3.sub hi4).const_mul _) ?_
    filter_upwards [R.ae_b_le] with r hr
    have hr1 := r.2.2
    have hr0 := r.2.1
    have h1 := pow_expand M.n (M.A_mem_Icc hr1) (P.Fr_mem hr1)
    have hy : P.Fr r - M.A r = P.u r / ((M.m : ℝ) - 1) := by rw [P.Fr_eq]; ring
    rw [hy] at h1
    have h7 := R.hu δ P r ⟨hr, hr1⟩
    have h8 : P.u r ^ 2 ≤ (R.C₁ * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h7 2
    set E := P.Fr r ^ M.n - M.A r ^ M.n -
      (M.n : ℝ) * M.A r ^ (M.n - 1) * (P.u r / ((M.m : ℝ) - 1))
    have hid : ((M.m : ℝ) - 1) / M.n * ((r : ℝ) * P.Fr r ^ M.n - r * M.A r ^ M.n) =
        (r : ℝ) * M.A r ^ (M.n - 1) * P.u r + ((M.m : ℝ) - 1) / M.n * r * E := by
      simp only [E]; field_simp; ring
    rw [hid]
    have h9 : |((M.m : ℝ) - 1) / M.n * r * E| ≤ (M.m : ℝ) * M.n * R.C₁ ^ 2 * (δ : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((M.m : ℝ) - 1) / M.n * r * |E|
          ≤ ((M.m : ℝ) - 1) / M.n * r * ((M.n : ℝ) ^ 2 * (P.u r / ((M.m : ℝ) - 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = r * (M.n * P.u r ^ 2 / ((M.m : ℝ) - 1)) := by field_simp
        _ ≤ M.n * P.u r ^ 2 / ((M.m : ℝ) - 1) := mul_le_of_le_one_left (by positivity) hr1
        _ ≤ M.n * P.u r ^ 2 := div_le_self (by positivity) hm2
        _ ≤ M.n * (R.C₁ * δ) ^ 2 := mul_le_mul_of_nonneg_left h8 hn.le
        _ ≤ (M.m : ℝ) * (M.n * (R.C₁ * δ) ^ 2) := by
            refine le_mul_of_one_le_left (by positivity) (by linarith)
        _ = _ := by ring
    linarith [(abs_le.mp h9).1]
  rw [hsplit]
  have := (abs_le.mp hfirst).1
  nlinarith

/-- Weak smallness: a function dominated by `φ`, with a primitive dominated by `S`, integrates to
`o(δ)` against continuous functions. -/
lemma weak_o {g : ℝ → ℝ} (hg : ContinuousOn g (Icc M.a 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), (δ : ℝ) ≤ δ₀ →
      ∀ ψ w : ℝ → ℝ, IntervalIntegrable ψ volume M.a 1 → ContinuousOn w (Icc M.a 1) →
        (∀ x ∈ Icc M.a 1, w x - w M.a = ∫ t in M.a..x, ψ t) →
        (∀ᵐ x, x ∈ Ioc M.a 1 → |ψ x| ≤ |P.φ x|) → (∀ x ∈ Icc M.a 1, |w x| ≤ |P.S x|) →
        |∫ x in M.a..1, g x * ψ x| ≤ ε * δ := by
  obtain ⟨C, hC, hφ⟩ := R.φ_bd
  obtain ⟨C', δ₁, hC', hδ₁, hS⟩ := R.S_bd
  obtain ⟨K, hK, hw⟩ := weak_small M.ha1.le hg (ε := ε / (2 * (C + 1))) (by positivity)
  refine ⟨min δ₁ (ε / (2 * (K * C' + 1))), lt_min hδ₁ (by positivity), ?_⟩
  intro δ P hδ ψ w hψ hwc hprim hdom hdom'
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have h1 := hw ψ w (C * δ) (C' * (δ : ℝ) ^ 2) hψ hwc hprim
    (by filter_upwards [hdom] with x hx hmem; exact (hx hmem).trans (hφ δ P x hmem.2))
    (fun x hx => (hdom' x hx).trans (hS δ P (hδ.trans (min_le_left _ _)) x hx))
    (by positivity)
  refine h1.trans ?_
  have h2 : ε / (2 * (C + 1)) * (C * δ) * (1 - M.a) ≤ ε / 2 * δ := by
    have h3 : 1 - M.a ≤ 1 := by linarith [M.ha0]
    have h4 : C / (C + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc ε / (2 * (C + 1)) * (C * δ) * (1 - M.a) ≤ ε / (2 * (C + 1)) * (C * δ) * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (ε / 2 * δ) * (C / (C + 1)) := by field_simp
      _ ≤ (ε / 2 * δ) * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := mul_one _
  have h5 : K * (C' * (δ : ℝ) ^ 2) ≤ ε / 2 * δ := by
    have h6 := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h6
    have h7 : K * C' * δ ≤ ε / 2 := by nlinarith
    calc K * (C' * (δ : ℝ) ^ 2) = K * C' * δ * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 hδ0
  linarith

lemma virt_φ_small {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), (δ : ℝ) ≤ δ₀ →
      |∫ v in (0 : ℝ)..1, virt M v * P.φ v| ≤ ε * δ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := R.weak_o (virt_continuousOn M) (half_pos hε)
  obtain ⟨C, δ₂, hC, hδ₂, hS⟩ := R.S_bd
  refine ⟨min δ₁ (min δ₂ (ε / (2 * (C + 1)))), lt_min hδ₁ (lt_min hδ₂ (by positivity)), ?_⟩
  intro δ P hδ
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have ha0 := M.ha0
  have ha1 := M.ha1.le
  have hm := M.m_pos_real
  have h2 := h1 δ P (hδ.trans (min_le_left _ _)) P.φ P.S (P.φ_intervalIntegrable ha1 le_rfl)
    (P.S_cont.mono (Icc_subset_Icc ha0 le_rfl)) (fun x hx => P.S_sub ha1 hx.2)
    (Eventually.of_forall fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have h3 := hS δ P (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) M.a ⟨le_rfl, ha1⟩
  have hi : ∀ x ≤ 1, ∀ y ≤ 1, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun v => virt M v * P.φ v) volume x y := by
    intro x _ y _ hx hy
    obtain ⟨C, _, hb⟩ := R.φ_bd
    have := (ii_bdd_mul (P.φ_intervalIntegrable zero_le_one le_rfl)
      (fun v hv => hb δ P v hv.2) (virt_intervalIntegrable M zero_le_one le_rfl)).congr
        (g := fun v => virt M v * P.φ v) fun v _ => by ring
    exact this.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hx hy)
  have h4 : ∫ v in (0 : ℝ)..M.a, virt M v * P.φ v = -(1 / M.m) * P.S M.a := by
    unfold Pert.S
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ y : ℝ, y ≠ M.a := by simp [ae_iff, measure_singleton]
    filter_upwards [hae] with t ht hmem
    rw [uIoc_of_le ha0] at hmem
    unfold virt Market.A
    rw [M.hf_below t (lt_of_le_of_ne hmem.2 ht), M.hF_below t hmem.2]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 zero_le_one M.a ha1 ⟨le_rfl, zero_le_one⟩ ⟨ha0, ha1⟩)
    (hi M.a ha1 1 le_rfl ⟨ha0, ha1⟩ ⟨zero_le_one, le_rfl⟩), h4]
  have h5 : |-(1 / (M.m : ℝ)) * P.S M.a| ≤ ε / 2 * δ := by
    have h6 : 1 / (M.m : ℝ) ≤ 1 := (one_div_m_le_half M).trans (by norm_num)
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (M.m : ℝ))]
    refine (mul_le_of_le_one_left (abs_nonneg _) h6).trans (h3.trans ?_)
    have h7 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h7
    have h8 : C * δ ≤ ε / 2 := by nlinarith
    calc C * (δ : ℝ) ^ 2 = C * δ * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h8 hδ0
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 2 * δ + ε / 2 * δ := add_le_add h5 h2
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
lemma E2_small {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), (δ : ℝ) ≤ δ₀ →
      |P.E2| ≤ ε * δ := by
  obtain ⟨B, hB0, hB⟩ := M.f_bddAbove
  obtain ⟨δ₁, hδ₁, h1⟩ := R.weak_o (continuousOn_id.mul M.hf_cont) (half_pos hε)
  obtain ⟨C, δ₂, hC, hδ₂, hS⟩ := R.S_bd
  refine ⟨min δ₁ (min δ₂ (ε / (2 * (C * B + 1)))), lt_min hδ₁ (lt_min hδ₂ (by positivity)), ?_⟩
  intro δ P hδ
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have ha0 := M.ha0
  have ha1 := M.ha1.le
  have hSc : ContinuousOn P.S (Icc M.a 1) := P.S_cont.mono (Icc_subset_Icc ha0 le_rfl)
  have hφi := P.φ_intervalIntegrable ha1 le_rfl
  have hpos := posPart_indef ha1 hφi (fun x hx => P.S_sub ha1 hx.2) P.visit_sign
  have hθ01 : ∀ x ∈ Icc M.a 1, 0 ≤ P.θ.θ 0 x ∧ P.θ.θ 0 x ≤ 1 := fun x hx =>
    ⟨P.θ.hnonneg 0 x, P.θ.le_one 0 hx⟩
  have hθf := P.θ.mul_f_intervalIntegrable 0 ha1 le_rfl
  have hφθ := P.φθ_intervalIntegrable
  have h2 := h1 δ P (hδ.trans (min_le_left _ _)) (fun x => P.φ x * P.θ.θ 0 x)
    (fun x => max (P.S x) 0) hφθ (hSc.sup continuousOn_const) hpos
    (Eventually.of_forall fun x hx => by
      have := hθ01 x ⟨hx.1.le, hx.2⟩
      rw [abs_mul, abs_of_nonneg this.1]
      exact mul_le_of_le_one_right (abs_nonneg _) this.2)
    (fun x _ => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hSθ : IntervalIntegrable (fun x => P.S x * (P.θ.θ 0 x * M.f x)) volume M.a 1 :=
    hθf.continuousOn_mul (by rwa [uIcc_of_le ha1])
  have hgi : IntervalIntegrable (fun x => id x * M.f x * (P.φ x * P.θ.θ 0 x)) volume M.a 1 :=
    hφθ.continuousOn_mul (by rw [uIcc_of_le ha1]; exact continuousOn_id.mul M.hf_cont)
  have hE : P.E2 = (∫ x in M.a..1, id x * M.f x * (P.φ x * P.θ.θ 0 x)) -
      ∫ x in M.a..1, P.S x * (P.θ.θ 0 x * M.f x) := by
    unfold Pert.E2
    rw [← intervalIntegral.integral_sub hgi hSθ]
    exact intervalIntegral.integral_congr fun x _ => by simp only [id]; ring
  have h3 : |∫ x in M.a..1, P.S x * (P.θ.θ 0 x * M.f x)| ≤ ε / 2 * δ := by
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := M.a) (b := 1)
      (C := C * (δ : ℝ) ^ 2 * B) (f := fun x => P.S x * (P.θ.θ 0 x * M.f x)) (fun x hx => by
        rw [uIoc_of_le ha1] at hx
        have hx' : x ∈ Icc M.a 1 := ⟨hx.1.le, hx.2⟩
        have h5 := hS δ P (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) x hx'
        have h6 := M.f_nonneg_Iic hx.2
        have h7 := hθ01 x hx'
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg h7.1 h6)]
        exact mul_le_mul h5 ((mul_le_of_le_one_left h6 h7.2).trans (hB x hx.2))
          (mul_nonneg h7.1 h6) (by positivity))
    rw [Real.norm_eq_abs] at h4
    refine h4.trans ?_
    have h8 : |1 - M.a| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    refine (mul_le_of_le_one_right (by positivity) h8).trans ?_
    have h9 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h9
    have h10 : C * B * δ ≤ ε / 2 := by nlinarith
    calc C * (δ : ℝ) ^ 2 * B = C * B * δ * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h10 hδ0
  rw [hE]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ ε / 2 * δ + ε / 2 * δ := add_le_add h2 h3
    _ = _ := by ring

/-- On the path of play, revenue is the average of `Jr` at the symmetric distribution `A`. -/
lemma base_rev (P0 : Pert M κ lam ⟨0, le_rfl, zero_le_one⟩) :
    lSellerRev M (mixL ⟨0, le_rfl, zero_le_one⟩ (randSPA κ) lam) P0.θ 0 =
      (M.n : ℝ) * ∫ r : Icc (0 : ℝ) 1, Jr M M.A (r : ℝ) ∂(κ : Measure (Icc (0 : ℝ) 1)) := by
  rw [P0.revenue_eq]
  have hE : P0.E2 = 0 := by
    obtain ⟨δ₀, hδ₀, h⟩ := R.E2_small one_pos
    have := h _ P0 hδ₀.le
    simp only [mul_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  rw [hE, add_zero]
  refine congrArg (fun x => (M.n : ℝ) * x) (integral_congr_ae ?_)
  filter_upwards [R.ae_b_le] with r hr
  refine Jr_congr M r.2.2 fun v hv => ?_
  have := R.hu _ P0 v ⟨hr.trans hv.1, hv.2⟩
  simp only [mul_zero] at this
  rw [P0.Fr_eq, abs_eq_zero.mp (le_antisymm this (abs_nonneg _)), zero_div, add_zero]

/-- The gain from a small change, to first order. -/
lemma gain_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ)
      (P0 : Pert M κ lam ⟨0, le_rfl, zero_le_one⟩), (δ : ℝ) ≤ δ₀ →
      lSellerRev M (mixL δ (randSPA κ) lam) P.θ 0 ≤
        lSellerRev M (mixL ⟨0, le_rfl, zero_le_one⟩ (randSPA κ) lam) P0.θ 0 →
      (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * P.u r ∂(κ : Measure (Icc (0 : ℝ) 1))) +
        (δ / M.m) * (∫ v in (0 : ℝ)..1, drive M κ lam v * virt M v) ≤ ε * δ := by
  obtain ⟨C, hC, h1⟩ := R.avg_lower
  obtain ⟨δ₁, hδ₁, h2⟩ := R.virt_φ_small (by positivity : 0 < ε / 3)
  obtain ⟨δ₂, hδ₂, h3⟩ := R.E2_small (by positivity : 0 < ε / 3)
  refine ⟨min δ₁ (min δ₂ (ε / (3 * (C + 1)))), lt_min hδ₁ (lt_min hδ₂ (by positivity)), ?_⟩
  intro δ P P0 hδ hle
  have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
  have hn := M.n_pos_real
  have hm := M.m_pos_real
  rw [R.base_rev P0, P.revenue_eq] at hle
  have h4 := le_of_mul_le_mul_left hle hn
  have h5 := h1 δ P
  have h6 := (abs_le.mp (h2 δ P (hδ.trans (min_le_left _ _)))).2
  have h7 := (abs_le.mp (h3 δ P (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))))).1
  have h8 : C * (δ : ℝ) ^ 2 ≤ ε / 3 * δ := by
    have h9 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h9
    have h10 : C * δ ≤ ε / 3 := by nlinarith
    calc C * (δ : ℝ) ^ 2 = C * δ * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h10 hδ0
  have h11 : 1 / (M.m : ℝ) * (∫ v in (0 : ℝ)..1, virt M v * P.φ v) ≤ ε / 3 * δ := by
    have h12 : 1 / (M.m : ℝ) ≤ 1 := (one_div_m_le_half M).trans (by norm_num)
    calc _ ≤ 1 / (M.m : ℝ) * (ε / 3 * δ) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h12
  linarith

/-- **First-order condition.** -/
theorem first_order (heq : IsEquilibrium M (fun _ => randSPA κ)) {z : Icc (0 : ℝ) 1 → ℝ}
    (hz : Measurable z) {B : ℝ} (hB : ∀ r, |z r| ≤ B)
    (hlow : ∀ᵐ r : Icc (0 : ℝ) 1 ∂(κ : Measure (Icc (0 : ℝ) 1)), ∀ ε > 0, ∃ δ₀ > 0,
      ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), 0 < (δ : ℝ) → (δ : ℝ) ≤ δ₀ →
        (z r - ε) * δ ≤ P.u r) :
    (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * z r ∂(κ : Measure (Icc (0 : ℝ) 1))) +
      (1 / M.m) * (∫ v in (0 : ℝ)..1, drive M κ lam v * virt M v) ≤ 0 := by
  obtain ⟨σ, hσ⟩ := heq
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, le_rfl, zero_le_one⟩)
  have hC₁ := R.hC₁
  set μ := (κ : Measure (Icc (0 : ℝ) 1))
  let P : ∀ δ : Icc (0 : ℝ) 1, Pert M κ lam δ := fun δ => ⟨σ.visit _, σ.sr _⟩
  have hgain : ∀ δ, lSellerRev M (mixL δ (randSPA κ) lam) (P δ).θ 0 ≤
      lSellerRev M (mixL ⟨0, le_rfl, zero_le_one⟩ (randSPA κ) lam)
        (P ⟨0, le_rfl, zero_le_one⟩).θ 0 := by
    intro δ
    have h := hσ 0 (mixL δ (randSPA κ) lam)
    unfold ContinuationRule.payoff at h
    rw [Function.update_self] at h
    refine h.trans (le_of_eq ?_)
    simp only [P]
    have e : Function.update (fun _ : Fin M.m => randSPA κ) (0 : Fin M.m)
        (mixL ⟨0, le_rfl, zero_le_one⟩ (randSPA κ) lam) = fun _ => randSPA κ := by
      rw [mixL_zero]; exact Function.update_eq_self _ _
    rw [e, mixL_zero]
  let d : ℕ → Icc (0 : ℝ) 1 := fun j => ⟨1 / ((j : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
  have hd0 : ∀ j, 0 < (d j : ℝ) := fun j => by simp only [d]; positivity
  have hdt : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdev : ∀ δ₀ > 0, ∀ᶠ j in atTop, (d j : ℝ) ≤ δ₀ := fun δ₀ h =>
    (hdt.eventually (gt_mem_nhds h)).mono fun j hj => hj.le
  let q : ℕ → Icc (0 : ℝ) 1 → ℝ := fun j r => (P (d j)).u r / d j
  have hqc : ∀ j, Continuous (fun r : Icc (0 : ℝ) 1 => (P (d j)).u r) := fun j =>
    continuousOn_iff_continuous_domRestrict.mp ((P (d j)).u_cont.mono Icc_subset_Iic_self)
  have hwc : Continuous (fun r : Icc (0 : ℝ) 1 => (r : ℝ) * M.A r ^ (M.n - 1)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_id.mul
      ((M.A_continuousOn_Iic.mono Icc_subset_Iic_self).pow _))
  have hw0 : ∀ r : Icc (0 : ℝ) 1, 0 ≤ (r : ℝ) * M.A r ^ (M.n - 1) := fun r =>
    mul_nonneg r.2.1 (pow_nonneg (M.A_mem_Icc r.2.2).1 _)
  have hw1 : ∀ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) ≤ 1 := fun r =>
    (mul_le_of_le_one_left (pow_nonneg (M.A_mem_Icc r.2.2).1 _) r.2.2).trans
      (pow_le_one₀ (M.A_mem_Icc r.2.2).1 (M.A_mem_Icc r.2.2).2)
  have hqb : ∀ j, ∀ᵐ r : Icc (0 : ℝ) 1 ∂μ, |q j r| ≤ R.C₁ := by
    intro j
    filter_upwards [R.ae_b_le] with r hr
    have := R.hu _ (P (d j)) r ⟨hr, r.2.2⟩
    simp only [q]
    rw [abs_div, abs_of_pos (hd0 j), div_le_iff₀ (hd0 j)]; exact this
  -- dominated convergence for the truncated ratios
  have hlim : Tendsto (fun j => ∫ r, (r : ℝ) * M.A r ^ (M.n - 1) * min (q j r) (z r) ∂μ) atTop
      (𝓝 (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * z r ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => R.C₁ + B)
      (fun j => (hwc.measurable.mul (((hqc j).measurable.div_const _).min hz)).aestronglyMeasurable)
      (integrable_const _) (fun j => ?_) ?_
    · filter_upwards [hqb j] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 r)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw1 r)).trans ?_
      have h1 := abs_le.mp hr
      have h2 := abs_le.mp (hB r)
      rw [abs_le]
      exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩
    · filter_upwards [hlow] with r hr
      refine Tendsto.const_mul _ ?_
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨δ₀, hδ₀, h⟩ := hr (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := (hdev δ₀ hδ₀).exists_forall_of_atTop
      refine ⟨N, fun j hj => ?_⟩
      have h1 := h (d j) (P (d j)) (hd0 j) (hN j hj.le)
      have h2 : z r - ε / 2 ≤ q j r := by simp only [q]; rwa [le_div_iff₀ (hd0 j)]
      rw [Real.dist_eq, abs_lt]
      have h3 : z r - ε / 2 ≤ min (q j r) (z r) := le_min h2 (by linarith)
      have h4 : min (q j r) (z r) ≤ z r := min_le_right _ _
      constructor <;> linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨δ₀, hδ₀, hg⟩ := R.gain_lower hε
  have hbound : ∀ᶠ j in atTop, (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) *
      min (q j r) (z r) ∂μ) + (1 / M.m) * (∫ v in (0 : ℝ)..1, drive M κ lam v * virt M v) ≤ ε := by
    filter_upwards [hdev δ₀ hδ₀] with j hj
    have h1 := hg (d j) (P (d j)) (P ⟨0, le_rfl, zero_le_one⟩) hj (hgain _)
    have hqi : Integrable (fun r : Icc (0 : ℝ) 1 => (r : ℝ) * M.A r ^ (M.n - 1) * q j r) μ :=
      (hwc.mul ((hqc j).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : ∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * min (q j r) (z r) ∂μ ≤
        ∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * q j r ∂μ := by
      refine integral_mono_ae ?_ hqi (Eventually.of_forall fun r =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (hw0 r))
      refine Integrable.of_bound
        (hwc.measurable.mul (((hqc j).measurable.div_const _).min hz)).aestronglyMeasurable
        (R.C₁ + B) ?_
      filter_upwards [hqb j] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 r)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw1 r)).trans ?_
      have h1 := abs_le.mp hr
      have h2 := abs_le.mp (hB r)
      rw [abs_le]
      exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩
    have h3 : ∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * q j r ∂μ =
        (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * (P (d j)).u r ∂μ) / d j := by
      rw [← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun r => by simp only [q]; ring)
    have h4 : (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * (P (d j)).u r ∂μ) / d j +
        (1 / M.m) * (∫ v in (0 : ℝ)..1, drive M κ lam v * virt M v) ≤ ε := by
      have hne := (hd0 j).ne'
      have hm := M.m_pos_real.ne'
      refine le_of_mul_le_mul_right ?_ (hd0 j)
      refine le_trans (le_of_eq ?_) h1
      rw [add_mul, div_mul_cancel₀ _ hne]
      change _ = (∫ r : Icc (0 : ℝ) 1, (r : ℝ) * M.A r ^ (M.n - 1) * (P (d j)).u r ∂μ) + _
      ring
    linarith
  exact le_of_tendsto (hlim.add_const _) hbound

end Resp

end CompetingLotteries

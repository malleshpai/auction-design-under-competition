import CompetingLotteries.FirstOrder

/-!
# Traffic at a given reserve

Pointwise lower bounds on the extra traffic, in the form needed by `Resp.first_order`.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

lemma rateK_ge (M : Market) {v : ℝ} (hv : v ≤ 1) : (1 / 2 : ℝ) ^ (M.n - 2) ≤ rateK M v := by
  have hm1 := M.m_sub_one_pos_real
  have hn1 : (1 : ℝ) ≤ (M.n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M.n := by exact_mod_cast M.hn
    linarith
  have h1 : 1 ≤ (M.m : ℝ) / ((M.m : ℝ) - 1) := by rw [le_div_iff₀ hm1]; linarith
  have h2 : (1 / 2 : ℝ) ^ (M.n - 2) ≤ M.A v ^ (M.n - 2) :=
    pow_le_pow_left₀ (by norm_num) (A_ge_half M hv) _
  have h3 : 1 ≤ ((M.n : ℝ) - 1) * ((M.m : ℝ) / ((M.m : ℝ) - 1)) := by nlinarith
  unfold rateK
  exact h2.trans (le_mul_of_one_le_left (pow_nonneg (M.A_mem_Icc hv).1 _) h3)

lemma rateK_below (M : Market) {v : ℝ} (hv : v ≤ M.a) : rateK M v = rateK M M.a := by
  unfold rateK Market.A
  rw [M.hF_below v hv, M.hF_a]

namespace Resp

variable {M : Market} {κ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {lam : Lottery}
  (R : Resp M κ lam)

include R

/-- If the drive is at least `z K H` near `r`, then the extra traffic at `r` is at least `z δ`, up
to smaller terms. Values below `r` can be ignored if nobody sells there. -/
lemma u_lower {r z : ℝ} (hra : M.a ≤ r)
    (hright : ∃ η > 0, ∃ h > 0, r + η ≤ 1 ∧ ∀ v ∈ Ioo r (r + η),
      z * (rateK M v * resCDF κ v) ≤ drive M κ lam v ∧ h ≤ resCDF κ v)
    (hleft : (∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), P.S r = 0) ∨
      ∃ η > 0, ∃ h > 0, M.a ≤ r - η ∧ ∀ v ∈ Ioo (r - η) r,
        z * (rateK M v * resCDF κ v) ≤ drive M κ lam v ∧ h ≤ resCDF κ v) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), 0 < (δ : ℝ) → (δ : ℝ) ≤ δ₀ →
      (z - ε) * δ ≤ P.u r := by
  intro ε hε
  obtain ⟨C, hC, hφ⟩ := R.φ_exp
  obtain ⟨C', δ₁, hC', hδ₁, hS⟩ := R.S_bd
  obtain ⟨c, hc0, hc⟩ := exists_slope M
  set k₀ : ℝ := (1 / 2 : ℝ) ^ (M.n - 2) with hk₀
  have hk₀pos : 0 < k₀ := by positivity
  -- the pointwise growth condition
  have grow : ∀ h > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), (δ : ℝ) ≤ k₀ * h * ε / (C + 1) →
      ∀ v ≤ 1, z * (rateK M v * resCDF κ v) ≤ drive M κ lam v → h ≤ resCDF κ v →
      ∀ e, 0 ≤ e → P.u v ≤ (z - ε) * δ - e → k₀ * h * e ≤ P.φ v := by
    intro h hh δ P hδ v hv hD hH e he hu
    have hδ0 : (0 : ℝ) ≤ δ := δ.2.1
    have h1 := (abs_le.mp (hφ δ P v hv)).1
    rw [le_div_iff₀ (by positivity)] at hδ
    have hK := rateK_ge M hv
    have hKH : k₀ * h ≤ rateK M v * resCDF κ v :=
      mul_le_mul hK hH hh.le (rateK_pos M hv).le
    have h2 : (δ : ℝ) * (z * (rateK M v * resCDF κ v)) ≤ δ * drive M κ lam v :=
      mul_le_mul_of_nonneg_left hD hδ0
    have h3 : k₀ * h * (ε * δ + e) ≤ rateK M v * resCDF κ v * (z * δ - P.u v) :=
      mul_le_mul hKH (by linarith) (by positivity) ((by positivity : 0 ≤ k₀ * h).trans hKH)
    have h4 : C * (δ : ℝ) ^ 2 ≤ k₀ * h * ε * δ := by nlinarith
    nlinarith
  -- the right side
  obtain ⟨η, hη, h, hh, hrη, hR⟩ := hright
  have right : ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), 0 < (δ : ℝ) →
      (δ : ℝ) ≤ δ₀ → 0 ≤ P.S r → (z - ε) * δ ≤ P.u r := by
    set s := k₀ * h * c * η ^ 2 / 4 with hs
    have hs0 : 0 < s := by positivity
    refine ⟨min (min δ₁ (s / (2 * (C' + 1)))) (k₀ * h * ε / (C + 1)),
      lt_min (lt_min hδ₁ (by positivity)) (by positivity), fun δ P hδ0 hδ hSr => ?_⟩
    have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
    have hda := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hdb := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hdc := hδ.trans (min_le_right _ _)
    refine P.u_lower_right hc0 hc (k := k₀ * h) (by positivity) hη hra hrη (fun v hv e he hu =>
      grow h hh δ P hdc v (hv.2.le.trans hrη) (hR v hv).1 (hR v hv).2 e he hu) hSr ?_
    have h1 := (abs_le.mp (hS δ P hda (r + η) ⟨by linarith, hrη⟩)).2
    rw [le_div_iff₀ (by positivity)] at hdb
    have h2 : C' * (δ : ℝ) ^ 2 ≤ C' * δ := mul_le_mul_of_nonneg_left (by nlinarith) hC'
    rw [← hs]; nlinarith
  obtain ⟨δr, hδr, hright'⟩ := right
  rcases hleft with hzero | ⟨η', hη', h', hh', hrη', hL⟩
  · exact ⟨δr, hδr, fun δ P h0 h1 => hright' δ P h0 h1 (hzero δ P).ge⟩
  · set s := k₀ * h' * c * η' ^ 2 / 4 with hs
    have hs0 : 0 < s := by positivity
    have hr1 : r ≤ 1 := by linarith
    refine ⟨min δr (min (min δ₁ (s / (2 * (C' + 1)))) (k₀ * h' * ε / (C + 1))),
      lt_min hδr (lt_min (lt_min hδ₁ (by positivity)) (by positivity)), fun δ P hδ0 hδ' => ?_⟩
    rcases le_total 0 (P.S r) with hSr | hSr
    · exact hright' δ P hδ0 (hδ'.trans (min_le_left _ _)) hSr
    have hδ := hδ'.trans (min_le_right _ _)
    have hδ1 : (δ : ℝ) ≤ 1 := δ.2.2
    have hda := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hdb := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hdc := hδ.trans (min_le_right _ _)
    refine P.u_lower_left hc0 hc (k := k₀ * h') (by positivity) hη' hrη' hr1 (fun v hv e he hu =>
      grow h' hh' δ P hdc v (hv.2.le.trans hr1) (hL v hv).1 (hL v hv).2 e he hu) hSr ?_
    have h1 := (abs_le.mp (hS δ P hda (r - η') ⟨hrη', by linarith⟩)).1
    rw [le_div_iff₀ (by positivity)] at hdb
    have h2 : C' * (δ : ℝ) ^ 2 ≤ C' * δ := mul_le_mul_of_nonneg_left (by nlinarith) hC'
    rw [← hs]; nlinarith

/-- The extra traffic at the bottom, when some seller sells below `a`. -/
lemma u_lower_low (hI : 0 < ∫ t in (0 : ℝ)..M.a, resCDF κ t) {r : ℝ} (hr : r ≤ M.a) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), 0 < (δ : ℝ) → (δ : ℝ) ≤ δ₀ →
      ((∫ t in (0 : ℝ)..M.a, drive M κ lam t) /
        (rateK M M.a * ∫ t in (0 : ℝ)..M.a, resCDF κ t) - ε) * δ ≤ P.u r := by
  intro ε hε
  obtain ⟨C, hC, hφ⟩ := R.φ_exp
  obtain ⟨C', δ₁, hC', hδ₁, hS⟩ := R.S_bd
  have ha0 := M.ha0
  have ha1 := M.ha1.le
  have hK := rateK_pos M ha1
  set I := ∫ t in (0 : ℝ)..M.a, resCDF κ t
  set D := ∫ t in (0 : ℝ)..M.a, drive M κ lam t
  have hKI : 0 < rateK M M.a * I := mul_pos hK hI
  refine ⟨min δ₁ (rateK M M.a * I * ε / (C + C' + 1)), lt_min hδ₁ (by positivity), ?_⟩
  intro δ P hδ0 hδ
  rw [P.u_below hr]
  have h1 := (abs_le.mp (hS δ P (hδ.trans (min_le_left _ _)) M.a ⟨le_rfl, ha1⟩)).2
  have hDi := drive_intervalIntegrable M κ lam zero_le_one ha1
  have hHi := resCDF_intervalIntegrable κ 0 M.a
  have h2 := intervalIntegral.integral_mono_on ha0
    (((hDi.const_mul (δ : ℝ)).sub (hHi.const_mul (rateK M M.a * P.u M.a))).sub
      (intervalIntegrable_const (c := C * (δ : ℝ) ^ 2)))
    (P.φ_intervalIntegrable zero_le_one ha1) (fun t ht => by
      have h3 := (abs_le.mp (hφ δ P t (ht.2.trans ha1))).1
      rw [rateK_below M ht.2, P.u_below ht.2] at h3
      linarith)
  rw [intervalIntegral.integral_sub ((hDi.const_mul _).sub (hHi.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (hDi.const_mul _) (hHi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have h4 : δ * D - rateK M M.a * P.u M.a * I - M.a * (C * (δ : ℝ) ^ 2) ≤ P.S M.a := h2
  have h5 := hδ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h5
  have h6 : M.a * (C * (δ : ℝ) ^ 2) ≤ C * (δ : ℝ) ^ 2 := mul_le_of_le_one_left (by positivity) ha1
  have h7 : (C + C') * (δ : ℝ) ^ 2 ≤ rateK M M.a * I * ε * δ := by nlinarith
  rw [sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hKI]
  nlinarith

omit R in
lemma u_lower_one : ∀ ε > 0, ∃ δ₀ > 0, ∀ (δ : Icc (0 : ℝ) 1) (P : Pert M κ lam δ), 0 < (δ : ℝ) →
    (δ : ℝ) ≤ δ₀ → ((0 : ℝ) - ε) * δ ≤ P.u 1 := by
  intro ε hε
  refine ⟨1, one_pos, fun δ P hδ _ => ?_⟩
  rw [P.u_one]; nlinarith

end Resp

end CompetingLotteries

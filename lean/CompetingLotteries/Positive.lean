import CompetingLotteries.BICEmbedding

/-!
# Theorem 1(i), Proposition 3(i) and the "if" part of Corollary 1: the equilibria

* `lemmaB3`: `SPA(H*)^m` is a robust equilibrium under the conditions (P1)-(P3) (`Weak`).
* `proposition3_i`: the same, with (P3) stated as concavity of `p (1 - F(p))` on `[a, v*]`.
* `theorem3_random_reserve`: in particular, it is one whenever `ψ_m` is nondecreasing.
* `theorem1_covered`: `SPA(ρ*)^m` is a robust equilibrium if moreover `a > 0` and `ψ_m(a) ≥ 0`.

Both are obtained from the bounds of the library `AuctionCompetition` on the revenue of an
arbitrary anonymous incentive-compatible deviation, applied to the mechanism that a lottery
induces (`lotteryBIC`).
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable (M : Market)

/-! ### Theorem 1(i) -/

/-- The symmetric profile in which every seller offers `SPA(H*)`. -/
noncomputable def hStarProfile : Profile M := fun _ => spaHStar M

lemma isSR_RR_Sym_of_isSRL {θ : VisitStrategy M} (h : IsSRL M (hStarProfile M) θ) :
    IsSR_RR_Sym M (HStar M) θ := by
  unfold IsSRL at h
  unfold IsSR_RR_Sym
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  filter_upwards [h] with v hv hmem j k hj
  have h1 := hv hmem j k hj
  simp only [hStarProfile, lSurplus_spaHStar M (vs_effDist_monotoneOn θ _) hmem.2] at h1
  exact h1

lemma isSR_BIC_RR_of_isSRL {ν : Lottery} {θ : VisitStrategy M}
    (h : IsSRL M (Function.update (hStarProfile M) 0 ν) θ) :
    IsSR_BIC_RR M (HStar M) (lotteryBIC M ν θ) := by
  unfold IsSRL at h
  unfold IsSR_BIC_RR
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  filter_upwards [h] with v hv hmem
  have hθ : (lotteryBIC M ν θ).θ = θ := rfl
  rw [hθ, lotteryBIC_s1 M ν θ hmem]
  have hr : ∀ k : Fin M.m, k ≠ 0 →
      lSurplus M (Function.update (hStarProfile M) 0 ν k) (effDist M θ k) v =
        rrSurplus M (HStar M) (effDist M θ k) v := fun k hk => by
    rw [Function.update_of_ne hk]
    exact lSurplus_spaHStar M (vs_effDist_monotoneOn θ k) hmem.2
  have h0 : Function.update (hStarProfile M) 0 ν 0 = ν := Function.update_self _ _ _
  refine ⟨fun hpos k hk => ?_, fun j hj hpos => ⟨?_, fun k hk => ?_⟩⟩
  · have := hv hmem 0 k hpos
    rwa [hr k hk, h0] at this
  · have := hv hmem j 0 hpos
    rwa [hr j hj, h0] at this
  · have := hv hmem j k hpos
    rwa [hr k hk, hr j hj] at this

/-- Monotonicity of a continuous function extends to the end points of an interval. -/
lemma monotoneOn_Icc_of_Ioo {g : ℝ → ℝ} {x y : ℝ} (hxy : x < y) (hg : ContinuousOn g (Icc x y))
    (h : MonotoneOn g (Ioo x y)) : MonotoneOn g (Icc x y) := by
  have hcl : ∀ v ∈ Icc x y, Tendsto g (𝓝[Ioo x y] v) (𝓝 (g v)) := fun v hv =>
    (hg v hv).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hne : ∀ v ∈ Icc x y, (𝓝[Ioo x y] v).NeBot := fun v hv => by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hxy.ne]; exact hv
  intro p hp q hq hpq
  rcases hpq.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨w, hw⟩ := exists_between hlt
  have hw' : w ∈ Ioo x y := ⟨hp.1.trans_lt hw.1, hw.2.trans_le hq.2⟩
  have := hne p hp
  have := hne q hq
  have h1 : g p ≤ g w := by
    refine le_of_tendsto (hcl p hp) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hw.1)] with v hv hv'
    exact h hv hw' (le_of_lt hv')
  have h2 : g w ≤ g q := by
    refine ge_of_tendsto (hcl q hq) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hw.2)] with v hv hv'
    exact h hw' hv (le_of_lt hv')
  exact h1.trans h2

/-- The conditions (P1)–(P3) of Appendix B: `ψ_m` is nondecreasing on `[v*, 1]` and at most zero on
`[a, v*)`, and `v f(v) + F(v)` is nondecreasing on `[a, v*]`. The last one says that `p (1 - F(p))` is
concave there (`weak_iff_concave`). -/
def Weak : Prop :=
  MonotoneOn M.psi (Icc (rrVStar M) 1) ∧ (∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0) ∧
    MonotoneOn (fun v => v * M.f v + M.F v) (Icc M.a (rrVStar M))

/-- (P3) says that the revenue `p (1 - F(p))` of a monopolist who posts the price `p` is concave
on `[a, v*]`. -/
lemma weak_iff_concave : Weak M ↔
    MonotoneOn M.psi (Icc (rrVStar M) 1) ∧ (∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0) ∧
      ConcaveOn ℝ (Icc M.a (rrVStar M)) (fun p => p * (1 - M.F p)) := by
  unfold Weak
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hv := rrVStar_mem_Icc M
  have hv1 := rrVStar_lt_one M
  have hsub : Icc M.a (rrVStar M) ⊆ Icc M.a 1 := Icc_subset_Icc_right hv.2
  have hd : ∀ v ∈ Ioo M.a (rrVStar M),
      HasDerivAt (fun p => p * (1 - M.F p)) (1 - (v * M.f v + M.F v)) v := fun v hv' => by
    have := (hasDerivAt_id v).mul
      ((hasDerivAt_const v (1 : ℝ)).sub (M.hF_deriv_open v ⟨hv'.1, hv'.2.trans hv1⟩))
    refine this.congr_deriv ?_
    simp only [id, Pi.sub_apply]; ring
  have hc : ContinuousOn (fun p => p * (1 - M.F p)) (Icc M.a (rrVStar M)) :=
    continuousOn_id.mul (continuousOn_const.sub (M.F_continuousOn.mono hsub))
  have hLc : ContinuousOn (fun v => v * M.f v + M.F v) (Icc M.a (rrVStar M)) :=
    (continuousOn_id.mul (M.hf_cont.mono hsub)).add (M.F_continuousOn.mono hsub)
  constructor
  · intro h
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]; exact fun v hv' => (hd v hv').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hd x hx).deriv, (hd y hy).deriv]
      have := h (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
      simp only at this; linarith
  · intro h
    rcases hv.1.eq_or_lt with h0 | h0
    · rw [← h0, Icc_self]
      intro x hx y hy _
      rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
    refine monotoneOn_Icc_of_Ioo h0 hLc fun x hx y hy hxy => ?_
    have h1 := (h.subset Ioo_subset_Icc_self (convex_Ioo _ _)).antitoneOn_deriv
      (fun v hv' => (hd v hv').differentiableAt) hx hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv] at h1
    linarith

/-- Revenue comparison behind Theorem 1(i): against rivals at `SPA(H*)`, no lottery of seller `0`
earns more in any sequentially rational continuation than `SPA(H*)` does in any sequentially
rational continuation of the symmetric profile. -/
theorem hStar_deviation_bound (h : Weak M) (ν : Lottery)
    {θ θ' : VisitStrategy M} (hθ : IsSRL M (Function.update (hStarProfile M) 0 ν) θ)
    (hθ' : IsSRL M (hStarProfile M) θ') :
    lSellerRev M ν θ 0 ≤ lSellerRev M (spaHStar M) θ' 0 := by
  rw [lSellerRev_spaHStar, ← lotteryBIC_sellerRev]
  exact thm_random_reserve_eq_any_onPath M h.1 h.2.1 h.2.2 θ' (isSR_RR_Sym_of_isSRL M hθ') _
    (isSR_BIC_RR_of_isSRL M hθ)

/-- **Lemma B.3.** Under (P1)–(P3), `SPA(H*)^m` is a robust equilibrium. -/
theorem lemmaB3 (h : Weak M) : IsRobustEquilibrium M (hStarProfile M) :=
  robust_of_seller0 fun ν _ _ hθ hθ' => hStar_deviation_bound M h ν hθ hθ'

/-- **Proposition 3(i).** Suppose that `ψ_m` is nondecreasing on `[v*, 1]` and at most zero on
`[a, v*)`. If `p (1 - F(p))` is concave on `[a, v*]`, then `SPA(H*)^m` is a robust equilibrium. -/
theorem proposition3_i (h1 : MonotoneOn M.psi (Icc (rrVStar M) 1))
    (h2 : ∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0)
    (h3 : ConcaveOn ℝ (Icc M.a (rrVStar M)) (fun p => p * (1 - M.F p))) :
    IsRobustEquilibrium M (hStarProfile M) :=
  lemmaB3 M ((weak_iff_concave M).mpr ⟨h1, h2, h3⟩)

/-- **Theorem 1(i).** If `ψ_m` is nondecreasing on `[a, 1]`, then `SPA(H*)^m` is a robust
equilibrium, for every `a ≥ 0` and all `m, n ≥ 2`. -/
theorem theorem3_random_reserve (hpsi : MonotoneOn M.psi (Icc M.a 1)) :
    IsRobustEquilibrium M (hStarProfile M) :=
  lemmaB3 M (weak_of_monotone M hpsi)

/-- **Remark 1** for `SPA(H*)^m`: under (P1)–(P3), no anonymous incentive-compatible mechanism is a
profitable deviation. -/
theorem theorem3_against_any_BIC (h : Weak M) (B : AnonymousBICMech M)
    (hB : IsSR_BIC_RR M (HStar M) B) {θ' : VisitStrategy M}
    (hθ' : IsSRL M (hStarProfile M) θ') :
    B.sellerRev ≤ lSellerRev M (spaHStar M) θ' 0 := by
  rw [lSellerRev_spaHStar]
  exact thm_random_reserve_eq_any_onPath M h.1 h.2.1 h.2.2 θ' (isSR_RR_Sym_of_isSRL M hθ') B hB

/-! ### Public reserves: the "if" part of Corollary 1 -/

lemma a_pos_of_psi_a_nonneg (h : 0 ≤ M.psi M.a) : 0 < M.a := by
  rcases M.ha0.eq_or_lt with h0 | h0
  · rw [← h0] at h
    linarith [psi_zero_neg M h0.symm]
  · exact h0

/-- The symmetric profile in which every seller offers `SPA(ρ*)`. -/
noncomputable def rhoStarProfile : Profile M :=
  spaProfile M M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le

/-- When `ψ_m ≥ 0` on `[a, 1]`, `SPA(H*)` and `SPA(ρ*)` give the same interim surplus to every type in
`[a, 1]` under every visit strategy. -/
lemma lSurplus_rhoStar_eq_hStar (hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) (θ : VisitStrategy M) (j : Fin M.m)
    {v : ℝ} (hv : v ∈ Icc M.a 1) :
    lSurplus M (det (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le))
        (effDist M θ j) v = lSurplus M (spaHStar M) (effDist M θ j) v := by
  rw [lSurplus_det M _ (vs_effDist_monotoneOn θ j) hv.2,
    lSurplus_spaHStar M (vs_effDist_monotoneOn θ j) hv.2]
  exact (((cor_HStar_covered M hcov).2.2.2.2 θ j).2.1 v hv).symm

/-- When `ψ_m ≥ 0` on `[a, 1]`, `SPA(H*)` and `SPA(ρ*)` earn the same revenue under every visit strategy. -/
lemma lSellerRev_rhoStar_eq_hStar (hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) (θ : VisitStrategy M) (j : Fin M.m) :
    lSellerRev M (det (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le)) θ j =
      lSellerRev M (spaHStar M) θ j := by
  rw [lSellerRev_det, lSellerRev_spaHStar]
  exact ((cor_HStar_covered M hcov).2.2.2.2 θ j).2.2.symm

/-- Replacing `SPA(ρ*)` by `SPA(H*)` for all sellers in a set does not change which visit
strategies are sequentially rational. Stated for profiles that differ only in this way. -/
lemma isSRL_congr_surplus {μs μs' : Profile M} {θ : VisitStrategy M}
    (h : ∀ j, ∀ v ∈ Icc M.a 1,
      lSurplus M (μs j) (effDist M θ j) v = lSurplus M (μs' j) (effDist M θ j) v) :
    IsSRL M μs θ ↔ IsSRL M μs' θ := by
  unfold IsSRL
  rw [ae_restrict_iff' measurableSet_Icc, ae_restrict_iff' measurableSet_Icc]
  refine eventually_congr (Eventually.of_forall fun v => forall_congr' fun hv => ?_)
  simp only [fun j => h j v hv]

lemma isSRL_rhoStar_iff_hStar (hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) (θ : VisitStrategy M) :
    IsSRL M (rhoStarProfile M) θ ↔ IsSRL M (hStarProfile M) θ :=
  isSRL_congr_surplus M fun j _ hv => lSurplus_rhoStar_eq_hStar M hcov θ j hv

lemma isSRL_rhoStar_update_iff_hStar (hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) (ν : Lottery) (θ : VisitStrategy M) :
    IsSRL M (Function.update (rhoStarProfile M) 0 ν) θ ↔
      IsSRL M (Function.update (hStarProfile M) 0 ν) θ := by
  refine isSRL_congr_surplus M fun j v hv => ?_
  by_cases hj : j = 0
  · subst hj; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact lSurplus_rhoStar_eq_hStar M hcov θ j hv

/-- **Corollary 1, "if" part.** If `a > 0`, `ψ_m` is nondecreasing on `[a, 1]` and `ψ_m(a) ≥ 0`, then
`SPA(ρ*)^m` with `ρ* = (n-1)a / ((m-1)² + n - 1)` is a robust equilibrium. (The hypothesis
`a > 0` is implied by `ψ_m(a) ≥ 0`; see `a_pos_of_psi_a_nonneg`.) -/
theorem theorem1_covered (_ha : 0 < M.a) (hpsi : MonotoneOn M.psi (Icc M.a 1))
    (hcov : 0 ≤ M.psi M.a) : IsRobustEquilibrium M (rhoStarProfile M) := by
  refine robust_of_seller0
    (μ := det (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le)) fun ν θ θ' hθ hθ' => ?_
  have hcov := psi_nonneg_of_monotone M hpsi hcov
  have h := hStar_deviation_bound M (weak_of_monotone M hpsi) ν ((isSRL_rhoStar_update_iff_hStar M hcov ν θ).mp hθ)
    ((isSRL_rhoStar_iff_hStar M hcov θ').mp hθ')
  exact h.trans_eq (lSellerRev_rhoStar_eq_hStar M hcov θ' 0).symm

/-- **Remark 1** for `SPA(ρ*)^m`. The "if" part of Corollary 1 holds against any anonymous single-unit incentive-compatible
mechanism: in every sequentially rational continuation it earns at most the revenue of
`SPA(ρ*)^m`. -/
theorem remark1_against_any_BIC (ha : 0 < M.a) (hpsi : MonotoneOn M.psi (Icc M.a 1))
    (hcov : 0 ≤ M.psi M.a) (B : AnonymousBICMech M)
    (hB : B.IsSR_BIC M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le)
    {θ' : VisitStrategy M} (hθ' : IsSRL M (rhoStarProfile M) θ') :
    B.sellerRev ≤
      lSellerRev M (det (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le)) θ' 0 := by
  have h := end_to_end_remark1_bic M ha hpsi hcov B hB
  rw [lSellerRev_det]
  have h2 := (prop1_payoff_unique M (fun _ => M.rhoStar) (fun _ => M.rhoStar_nonneg)
    (fun _ => (int_rhoStar_lt_one M).le) (isSRL_spaProfile_iff.mp hθ')
    (prop1_symmetric M M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le).1).2.2.2 0
  rw [h2]; exact h

/-- **Lemma B.2, second part.** If `ψ_m ≥ 0` on `[a, 1]`, then `v* = a`, `H*(v) = (v/a)^{(n-1)/(m-1)²}` on `[0, a]`,
the mean of `H*` is `ρ*`, and `SPA(H*)` and `SPA(ρ*)` are interchangeable: every visit strategy
gives the same surplus to every type and the same revenue to every seller under both. -/
theorem corollary2_covered (hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) :
    rrVStar M = M.a ∧
    (∀ v ∈ Icc (0 : ℝ) M.a,
      HStar M v = (v / M.a) ^ (((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2)) ∧
    (∫ v in (0 : ℝ)..M.a, (1 - HStar M v)) = M.rhoStar ∧
    (∀ (θ : VisitStrategy M) (j : Fin M.m),
      (∀ v ∈ Icc M.a 1,
        lSurplus M (spaHStar M) (effDist M θ j) v =
          lSurplus M (det (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le))
            (effDist M θ j) v) ∧
      lSellerRev M (spaHStar M) θ j =
        lSellerRev M (det (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le)) θ j) := by
  obtain ⟨_, h1, h2, h3, _⟩ := cor_HStar_covered M hcov
  exact ⟨h1, h2, h3, fun θ j => ⟨fun v hv => (lSurplus_rhoStar_eq_hStar M hcov θ j hv).symm,
    (lSellerRev_rhoStar_eq_hStar M hcov θ j).symm⟩⟩

/-- **The factorization behind Corollary 2(ii).** `H* = H_1^{n-1}`, where `H_1` does not depend on `n`: as a distribution,
the reserve is the maximum of `n - 1` independent draws from `H_1`. -/
theorem corollary2_factorization :
    (∀ (M : Market) (v : ℝ), HStar M v = (H1 M v) ^ (M.n - 1)) ∧
    (∀ (M₁ M₂ : Market), M₁.m = M₂.m → M₁.a = M₂.a → M₁.F = M₂.F → M₁.f = M₂.f →
      rrVStar M₁ = rrVStar M₂ ∧ H1 M₁ = H1 M₂) :=
  ⟨HStar_eq_H1_pow, H1_independent_of_n⟩

/-- **Corollary 2(i).** For values uniform on `[0, 1]`, `v* = 1/(m+1)` and `H*` has a closed
form; `SPA(H*)^m` is a robust equilibrium. -/
theorem corollary2_uniform (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let M := uniformMarket m n hm hn
    IsRobustEquilibrium M (hStarProfile M) ∧
    rrVStar M = 1 / ((m : ℝ) + 1) ∧
    ∀ v ∈ Icc (0 : ℝ) (1 / ((m : ℝ) + 1)),
      HStar M v =
        (((m : ℝ) + 1) * v *
          ((m : ℝ) ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) - 1 + v))) ^ (m ^ 2)) ^
          (((n : ℝ) - 1) / ((m : ℝ) - 1) ^ 2) := by
  intro M
  refine ⟨theorem3_random_reserve M ?_, cor_HStar_uniform m n hm hn⟩
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hF : ∀ v ∈ Icc (0 : ℝ) 1, M.F v = v := by
    intro v hv
    change (if v ≤ 0 then (0 : ℝ) else v) = v
    split_ifs with h
    · exact le_antisymm hv.1 h
    · rfl
  have hf : ∀ v ∈ Icc (0 : ℝ) 1, M.f v = 1 := by
    intro v hv
    change (if v < 0 then (0 : ℝ) else 1) = 1
    rw [ite_eq_right (not_lt.mpr hv.1)]
  intro x hx y hy hxy
  unfold Market.psi
  have hx' : x ∈ Icc (0 : ℝ) 1 := hx
  have hy' : y ∈ Icc (0 : ℝ) 1 := hy
  rw [hF x hx', hF y hy', hf x hx', hf y hy']
  have hm0 : (0 : ℝ) < (M.m : ℝ) * 1 := by rw [mul_one]; exact M.m_pos_real
  have : (1 - y) / ((M.m : ℝ) * 1) ≤ (1 - x) / ((M.m : ℝ) * 1) :=
    div_le_div_of_nonneg_right (by linarith) hm0.le
  linarith

end CompetingLotteries

import CompetingLotteries.Equilibrium

/-!
# Online Appendix, Proposition O.4.1: asymmetric deterministic auctions in a large duopoly

The existing library shows that, for `n` large, every pair of second price auctions in a duopoly
(within the stated range of reserves) admits a deviation that is profitable for one choice of
sequentially rational continuations. Continuation revenue is unique after such pairs and after
unilateral deterministic deviations from them, so no such pair is an equilibrium of the game.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-- The deterministic profile in which seller `j` offers `SPA(r j)`. -/
noncomputable def spaVector (M : Market) (r : Fin M.m → ℝ) (hr0 : ∀ j, 0 ≤ r j)
    (hr1 : ∀ j, r j ≤ 1) : Profile M :=
  fun j => det (SPA (r j) (hr0 j) (hr1 j))

lemma isSR_relabel {M : Market} {ms : Fin M.m → HierarchicalMech} {θ : VisitStrategy M}
    (h : IsSR M ms θ) (e : Equiv.Perm (Fin M.m)) : IsSR M (ms ∘ e) (relabel θ e) := by
  filter_upwards [h] with v hv j k hj
  exact hv (e j) (e k) hj

lemma hasProfitableDeviation_of_comp {M : Market} {ms : Fin M.m → HierarchicalMech}
    (e : Equiv.Perm (Fin M.m)) (h : HasProfitableDeviation M (ms ∘ e)) :
    HasProfitableDeviation M ms := by
  obtain ⟨j, m, θb, θd, hb, hd, hlt⟩ := h
  refine ⟨e j, m, relabel θb e.symm, relabel θd e.symm, ?_, ?_, ?_⟩
  · have := isSR_relabel hb e.symm
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  · have := isSR_relabel hd e.symm
    convert this using 1
    funext k
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_eq]
  · have h1 : ∀ (m' : HierarchicalMech) (θ : VisitStrategy M),
        sellerRev M m' (relabel θ e.symm) (e j) = sellerRev M m' θ j := by
      intro m' θ
      change sellerRev M m' θ (e.symm (e j)) = _
      rw [Equiv.symm_apply_apply]
    rw [h1, h1]; exact hlt

/-- In a duopoly, one profitable pair of continuations after a deterministic deviation from a pair
of second price auctions rules out equilibrium under every continuation rule. -/
theorem not_equilibrium_of_hasProfitableDeviation {M : Market} (hm : M.m = 2)
    {r : Fin M.m → ℝ} {hr0 : ∀ j, 0 ≤ r j} {hr1 : ∀ j, r j ≤ 1}
    (h : HasProfitableDeviation M (fun j => SPA (r j) (hr0 j) (hr1 j))) :
    ¬ IsEquilibrium M (spaVector M r hr0 hr1) := by
  obtain ⟨j, m, θb, θd, hb, hd, hlt⟩ := h
  refine not_equilibrium_of_gain j (det m) fun θ θ' hθ hθ' => ?_
  unfold spaVector at hθ hθ' ⊢
  rw [update_det (fun j => SPA (r j) (hr0 j) (hr1 j)), isSRL_det_iff] at hθ
  rw [isSRL_det_iff] at hθ'
  rw [lSellerRev_det, lSellerRev_det]
  have h1 := (prop1_payoff_unique M r hr0 hr1 hθ' hb).2.2.2 j
  set k := Equiv.swap 0 j (rivalIdx M) with hk
  have hprof : (Function.update (fun j => SPA (r j) (hr0 j) (hr1 j)) j m) ∘ (Equiv.swap 0 j) =
      unilateralProfile M m (r k) (hr0 k) (hr1 k) := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [unilateralProfile]
    · have hiv : i = rivalIdx M := by
        apply Fin.ext
        have h1 := i.isLt
        have h2 : i.val ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
        simp only [rivalIdx]; omega
      have hne : Equiv.swap 0 j i ≠ j := by
        intro h
        have := congrArg (Equiv.swap 0 j) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact hi this
      simp only [Function.comp_apply, Function.update_of_ne hne, unilateralProfile,
        ite_eq_right hi]
      subst hiv; rfl
  have hd' : IsSR M (Function.update (fun j => SPA (r j) (hr0 j) (hr1 j)) j m) θd := by
    convert hd using 1
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have e1 := isSR_relabel hθ (Equiv.swap 0 j)
  have e2 := isSR_relabel hd' (Equiv.swap 0 j)
  rw [hprof] at e1 e2
  have h2 := (prop2_payoff_unique M m (r k) (hr0 k) (hr1 k) e1 e2).2.2.2 0
  simp only [unilateralProfile, ite_true] at h2
  have h3 : ∀ θ : VisitStrategy M,
      sellerRev M m (relabel θ (Equiv.swap 0 j)) 0 = sellerRev M m θ j := by
    intro θ
    change sellerRev M m θ (Equiv.swap 0 j 0) = _
    rw [Equiv.swap_apply_left]
  rw [h3, h3] at h2
  rw [h1, h2]; exact hlt

/-- From ordered pairs `(r_L, r_H)`, seller `0` having the lower reserve, to arbitrary pairs. -/
lemma not_equilibrium_of_ordered {M : Market} (hm : M.m = 2) {lo : ℝ}
    (h : ∀ (rL rH : ℝ) (h0 : 0 ≤ rL) (_ : lo ≤ rL) (hLH : rL ≤ rH) (h1 : rH ≤ 1),
      HasProfitableDeviation M
        (duopolySPAProfile M rL rH h0 (hLH.trans h1) (h0.trans hLH) h1))
    (r : Fin M.m → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) (hlo : ∀ j, lo ≤ r j) :
    ¬ IsEquilibrium M (spaVector M r hr0 hr1) := by
  apply not_equilibrium_of_hasProfitableDeviation hm
  have hriv : ∀ i : Fin M.m, i ≠ 0 → i = rivalIdx M := by
    intro i hi
    apply Fin.ext
    have h1 := i.isLt
    have h2 : i.val ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
    simp only [rivalIdx]; omega
  rcases le_total (r 0) (r (rivalIdx M)) with hle | hle
  · convert h (r 0) (r (rivalIdx M)) (hr0 _) (hlo _) hle (hr1 _) using 1
    funext i
    by_cases hi : i = 0
    · subst hi; simp [duopolySPAProfile, seller0]
    · have := hriv i hi
      subst this
      have h0 : rivalIdx M ≠ seller0 M := hi
      simp [duopolySPAProfile, h0]
  · apply hasProfitableDeviation_of_comp (Equiv.swap 0 (rivalIdx M))
    convert h (r (rivalIdx M)) (r 0) (hr0 _) (hlo _) hle (hr1 _) using 1
    funext i
    by_cases hi : i = 0
    · subst hi; simp [duopolySPAProfile, seller0]
    · have := hriv i hi
      subst this
      have h0 : rivalIdx M ≠ seller0 M := hi
      simp [duopolySPAProfile, h0]

/-- **Proposition O.4.1, first part.** In a duopoly with `ψ₂(a) < 0`, for all large `n` no pair of
second price auctions, symmetric or not, is an equilibrium. -/
theorem prop3_uncovered (M : Market) (hm : M.m = 2) (hpsi : M.psi M.a < 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (r : Fin (M.br_atN n).m → ℝ) (hr0 : ∀ j, 0 ≤ r j)
      (hr1 : ∀ j, r j ≤ 1), ¬ IsEquilibrium (M.br_atN n) (spaVector (M.br_atN n) r hr0 hr1) := by
  obtain ⟨N₀, h⟩ := thm_duopoly_uncond_part1 M hm hpsi
  exact ⟨N₀, fun n hn r hr0 hr1 => not_equilibrium_of_ordered (M := M.br_atN n) hm (lo := 0)
    (fun rL rH h0 _ hLH h1 => h n hn rL rH h0 hLH h1) r hr0 hr1 hr0⟩

/-- In particular this holds when `a = 0`. -/
theorem prop3_a_zero (M : Market) (hm : M.m = 2) (ha : M.a = 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (r : Fin (M.br_atN n).m → ℝ) (hr0 : ∀ j, 0 ≤ r j)
      (hr1 : ∀ j, r j ≤ 1), ¬ IsEquilibrium (M.br_atN n) (spaVector (M.br_atN n) r hr0 hr1) := by
  obtain ⟨N₀, h⟩ := thm_duopoly_uncond_a0 M hm ha
  exact ⟨N₀, fun n hn r hr0 hr1 => not_equilibrium_of_ordered (M := M.br_atN n) hm (lo := 0)
    (fun rL rH h0 _ hLH h1 => h n hn rL rH h0 hLH h1) r hr0 hr1 hr0⟩

/-- **Proposition O.4.1, second part.** In a duopoly with `a > 0` and `ψ₂(a) ≠ 0`, for all large `n` no
pair of second price auctions with both reserves at least `a` is an equilibrium. -/
theorem prop3_binding (M : Market) (hm : M.m = 2) (ha : 0 < M.a) (hpsi : M.psi M.a ≠ 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (r : Fin (M.br_atN n).m → ℝ) (hr0 : ∀ j, 0 ≤ r j)
      (hr1 : ∀ j, r j ≤ 1), (∀ j, M.a ≤ r j) →
      ¬ IsEquilibrium (M.br_atN n) (spaVector (M.br_atN n) r hr0 hr1) := by
  obtain ⟨N₀, h⟩ := thm_duopoly_uncond_part2 M hm ha hpsi
  exact ⟨N₀, fun n hn r hr0 hr1 hra => not_equilibrium_of_ordered (M := M.br_atN n) hm (lo := M.a)
    (fun rL rH _ hlo hLH h1 => h n hn rL rH hlo hLH h1) r hr0 hr1 hra⟩

end CompetingLotteries

import AuctionCompetition
import CompetingLotteries

/-!
Prints the axioms behind each headline theorem of the paper, and then checks every theorem declared
in the namespaces `AuctionCompetition` and `CompetingLotteries`. Only `propext`, `Classical.choice`
and `Quot.sound` should appear; a `sorry` would show up as `sorryAx`.
Run with `lake env lean AxiomCheck.lean`.
-/

open CompetingLotteries

#print axioms lAlloc_eq_average_exPost
#print axioms lPayment_eq_average_exPost
#print axioms prop1_sr_exists_lottery
#print axioms exists_continuationRule
#print axioms IsRobustEquilibrium.isEquilibrium
#print axioms theorem1_covered
#print axioms theorem2_asking_price
#print axioms theorem2_not_equilibrium
#print axioms theorem2_a_zero
#print axioms prop2_i
#print axioms prop2_ii
#print axioms corollary1_duopoly
#print axioms prop3_uncovered
#print axioms prop3_binding
#print axioms theorem3_random_reserve
#print axioms corollary2_covered
#print axioms corollary2_factorization
#print axioms corollary2_uniform
#print axioms corollary2_uniform_two_two
#print axioms corollary2_many_buyers
#print axioms example1_pareto
#print axioms remark1_against_any_BIC
#print axioms theorem3_against_any_BIC
#print axioms theorem4_uniqueness
#print axioms theorem4_robust
#print axioms theorem4_payoffs
#print axioms proposition2_ii
#print axioms corollary1
#print axioms noAtoms
#print axioms ironing
#print axioms necessity
#print axioms theorem1_ii
#print axioms theorem1_iii
#print axioms lemmaB3
#print axioms proposition3_i
#print axioms proposition3_ii
#print axioms random_unique

open Lean Elab Command

elab "#audit_axioms" ns:ident : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    if ns.getId.isPrefixOf n && !n.isInternal then
      if let .thmInfo _ := ci then
        nThm := nThm + 1
        let axs ← liftCoreM (collectAxioms n)
        let extra := axs.filter (fun a => !std.contains a)
        if extra.size > 0 then bad := bad.push (n, extra)
  if bad.isEmpty then
    logInfo m!"{ns.getId}: checked {nThm} theorems; only the three standard axioms are used"
  else
    logError m!"{ns.getId}: nonstandard axioms: {bad}"

#audit_axioms AuctionCompetition
#audit_axioms CompetingLotteries

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace StableMarriage

structure Profile (n : ℕ) where
  manRank : Fin n → Equiv.Perm (Fin n)
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

instance {n : ℕ} : Fintype (Profile n) :=
  Fintype.ofEquiv
    ((Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.manRank, p.womanRank)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

structure ProposalState (n : ℕ) where
  next : Fin n → ℕ
  held : Fin n → Option (Fin n)

def proposalStep {n : ℕ} (p : Profile n) (s : ProposalState n) : ProposalState n :=
  match (List.finRange n).find? (fun m ↦ s.next m < n ∧ ∀ w, s.held w ≠ some m) with
  | none => s
  | some m =>
    if h : s.next m < n then
      let w := (p.manRank m).symm ⟨s.next m, h⟩
      let accept := match s.held w with
        | none => true
        | some old => decide (p.womanRank w m < p.womanRank w old)
      ⟨Function.update s.next m (s.next m + 1),
        if accept then Function.update s.held w (some m) else s.held⟩
    else s

def deferredAcceptance {n : ℕ} (p : Profile n) : ProposalState n :=
  (proposalStep p)^[n * n] ⟨fun _ ↦ 0, fun _ ↦ none⟩

def numProposals {n : ℕ} (p : Profile n) : ℕ :=
  ∑ m, (deferredAcceptance p).next m

end StableMarriage

namespace KnuthStableMarriage

open StableMarriage

abbrev Priorities (n : ℕ) := Fin n → Equiv.Perm (Fin n)

noncomputable def expectedProposals {n : ℕ} (Q : Priorities n) : ℝ :=
  (∑ P : Priorities n, (StableMarriage.numProposals ⟨P, Q⟩ : ℝ)) /
    Fintype.card (Priorities n)

end KnuthStableMarriage

namespace KnuthStableMarriage

theorem harmonic_residual (n : ℕ) (Q : Priorities n) :
    (∑ P : Priorities n, ∑ m,
      (harmonic (n - (StableMarriage.deferredAcceptance ⟨P, Q⟩).next m) : ℝ)) =
      (Fintype.card (Priorities n) : ℝ) * ((n : ℝ) - 1) * harmonic n := by
  sorry

theorem expectedProposals_bounds (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n) :
    (n : ℝ) ≤ expectedProposals Q ∧
    ((n : ℝ) ^ 2 - expectedProposals Q) * (harmonic (n - 1) : ℝ) ≤
      ((n : ℝ) - 1) ^ 2 * (harmonic n : ℝ) := by
  sorry

theorem minimum_proposals_le_two (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n)
    (h₂ : n ≤ 2) :
    (n + 1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  sorry

end KnuthStableMarriage

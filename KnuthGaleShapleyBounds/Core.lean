module

public import KnuthGaleShapleyBounds.Defs
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace KnuthStableMarriage

open StableMarriage

def run {n : ℕ} (p : Profile n) (t : ℕ) : ProposalState n :=
  (proposalStep p)^[t] ⟨fun _ => 0, fun _ => none⟩

variable {n : ℕ}

def pick (s : ProposalState n) : Option (Fin n) :=
  (List.finRange n).find? (fun m ↦ s.next m < n ∧ ∀ w, s.held w ≠ some m)

def vac (s : ProposalState n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => s.held w = none)

def move (s : ProposalState n) (m w : Fin n) (b : Bool) :
    ProposalState n :=
  ⟨Function.update s.next m (s.next m + 1),
    if b then Function.update s.held w (some m) else s.held⟩

def consent (Q : Priorities n) (s : ProposalState n) (m w : Fin n) : Bool :=
  match s.held w with
  | none => true
  | some x => decide (Q w m < Q w x)

lemma run_succ (p : Profile n) (t : ℕ) :
    run p (t + 1) = proposalStep p (run p t) := by
  unfold run
  rw [Function.iterate_succ_apply']

lemma picked {s : ProposalState n} {m : Fin n} (e : pick s = some m) :
    s.next m < n ∧ ∀ w, s.held w ≠ some m := by
  unfold pick at e
  simpa using List.find?_some e

lemma idle (p : Profile n) {s : ProposalState n} (e : pick s = none) :
    proposalStep p s = s := by
  unfold pick at e
  simp only [proposalStep, e]

lemma step (p : Profile n) {s : ProposalState n} {m : Fin n}
    (e : pick s = some m) (i : Fin n) (hi : s.next m = i.val) :
    proposalStep p s =
      move s m ((p.manRank m).symm i)
        (consent p.womanRank s m ((p.manRank m).symm i)) := by
  rcases i with ⟨k, hk⟩
  change s.next m = k at hi
  subst k
  unfold pick at e
  cases h : s.held ((p.manRank m).symm ⟨s.next m, hk⟩) <;>
    simp only [proposalStep, e, dif_pos hk, move, consent, h] <;>
    rfl

structure Good (p : Profile n) (s : ProposalState n) : Prop where
  bound : ∀ x, s.next x ≤ n
  used : ∀ x (i : Fin n), i.val < s.next x →
    s.held ((p.manRank x).symm i) ≠ none
  unique : ∀ x v w, s.held v = some x → s.held w = some x → v = w
  positive : ∀ x w, s.held w = some x → 0 < s.next x

lemma good_move {p : Profile n} {s : ProposalState n} {m : Fin n}
    (g : Good p s) (e : pick s = some m) (i : Fin n)
    (hi : s.next m = i.val) (b : Bool)
    (hb : s.held ((p.manRank m).symm i) = none → b = true) :
    Good p (move s m ((p.manRank m).symm i) b) := by
  let w := (p.manRank m).symm i
  let u := move s m w b
  have keep (v : Fin n) (hv : v ≠ w) : u.held v = s.held v := by
    cases b <;> simp [u, move, hv]
  have hw : u.held w = some m ∨
      (u.held w = s.held w ∧ s.held w ≠ none) := by
    by_cases h : b = true
    · left
      simp [u, move, h]
    · right
      exact ⟨by simp [u, move, h], fun hv => h (hb hv)⟩
  have occupied : u.held w ≠ none := by
    rcases hw with h | ⟨h, h'⟩
    · simp [h]
    · rw [h]
      exact h'
  have persist (v : Fin n) (h : s.held v ≠ none) : u.held v ≠ none := by
    by_cases hv : v = w
    · subst v
      exact occupied
    · rw [keep v hv]
      exact h
  have origin (v x : Fin n) (h : u.held v = some x) :
      (x = m ∧ v = w) ∨ (x ≠ m ∧ s.held v = some x) := by
    by_cases hv : v = w
    · subst v
      rcases hw with h' | ⟨h', _⟩
      · exact Or.inl ⟨Option.some.inj (h.symm.trans h'), rfl⟩
      · have hx := h'.symm.trans h
        exact Or.inr ⟨fun hx' => (picked e).2 w (hx' ▸ hx), hx⟩
    · have hx := (keep v hv).symm.trans h
      exact Or.inr ⟨fun hx' => (picked e).2 v (hx' ▸ hx), hx⟩
  change Good p u
  constructor
  · intro x
    by_cases hx : x = m
    · subst x
      simpa [u, move] using (picked e).1
    · simpa [u, move, hx] using g.bound x
  · intro x j hj
    by_cases hx : x = m
    · subst x
      simp only [u, move, Function.update_self] at hj
      by_cases h : j.val < s.next m
      · exact persist _ (g.used m j h)
      · have hji : j = i := Fin.ext (by omega)
        subst j
        exact occupied
    · simp [u, move, hx] at hj
      exact persist _ (g.used x j hj)
  · intro x v z hv hz
    rcases origin v x hv with ⟨hx, hv'⟩ | ⟨hx, hv'⟩ <;>
      rcases origin z x hz with ⟨hy, hz'⟩ | ⟨hy, hz'⟩
    · exact hv'.trans hz'.symm
    · exact (hy hx).elim
    · exact (hx hy).elim
    · exact g.unique x v z hv' hz'
  · intro x v hv
    rcases origin v x hv with ⟨hx, _⟩ | ⟨hx, h⟩
    · subst x
      simp [u, move]
    · simpa [u, move, hx] using g.positive x v h

lemma run_good (p : Profile n) (t : ℕ) : Good p (run p t) := by
  induction t with
  | zero =>
    change Good p ⟨fun _ => 0, fun _ => none⟩
    constructor <;> simp
  | succ t ih =>
    rw [run_succ]
    generalize run p t = s at ih ⊢
    cases e : pick s with
    | none => rwa [idle p e]
    | some m =>
      let i : Fin n := ⟨s.next m, (picked e).1⟩
      rw [step p e i rfl]
      apply good_move ih e i rfl
      intro h
      simp [consent, h]

lemma active_vac {p : Profile n} {s : ProposalState n} {m : Fin n}
    (g : Good p s) (e : pick s = some m) : 0 < (vac s).card := by
  by_contra h
  have hall : ∀ v, ∃ x, s.held v = some x := by
    intro v
    cases hv : s.held v with
    | none => exact (h (Finset.card_pos.mpr ⟨v, by simp [vac, hv]⟩)).elim
    | some x => exact ⟨x, rfl⟩
  choose f hf using hall
  have hinj : Function.Injective f := by
    intro v w hv
    exact g.unique (f w) v w (by rw [hf, hv]) (hf w)
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.mp hinj) m
  exact (picked e).2 v (by rw [hf, hv])

lemma shift {A : Type} [AddCommMonoid A] (f : ℕ → A)
    (s : ProposalState n) (m w : Fin n) (b : Bool) :
    (∑ x, f ((move s m w b).next x)) + f (s.next m) =
      (∑ x, f (s.next x)) + f (s.next m + 1) := by
  have he :
      (∑ x ∈ Finset.univ.erase m, f ((move s m w b).next x)) =
        ∑ x ∈ Finset.univ.erase m, f (s.next x) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [move, (Finset.mem_erase.mp hx).1]
  rw [← Finset.add_sum_erase Finset.univ
        (fun x => f ((move s m w b).next x)) (Finset.mem_univ m),
      ← Finset.add_sum_erase Finset.univ
        (fun x => f (s.next x)) (Finset.mem_univ m), he]
  simp only [move, Function.update_self]
  ac_rfl

lemma finish (p : Profile n) :
    (vac (run p (n * n))).card = 0 ∧
      ∀ x, 1 ≤ (run p (n * n)).next x := by
  have progress : ∀ t, pick (run p t) ≠ none → (∑ x, (run p t).next x) = t := by
    intro t
    induction t with
    | zero => simp [run]
    | succ t ih =>
      rw [run_succ]
      generalize run p t = s at ih ⊢
      intro ha
      cases e : pick s with
      | none =>
        rw [idle p e] at ha
        exact (ha e).elim
      | some m =>
        have ht := ih (by simp [e])
        let i : Fin n := ⟨s.next m, (picked e).1⟩
        have hu : ∀ w b, (∑ x, (move s m w b).next x) = t + 1 := by
          intro w b
          have h := shift (fun k => k) s m w b
          rw [ht] at h
          omega
        rw [step p e i rfl]
        exact hu _ _
  have g := run_good p (n * n)
  have ht := progress (n * n)
  generalize run p (n * n) = s at g ht ⊢
  have stop : pick s = none := by
    cases e : pick s with
    | none => rfl
    | some m =>
      have hlt : (∑ x, s.next x) < ∑ _x : Fin n, n :=
        Finset.sum_lt_sum (fun x _ => g.bound x)
          ⟨m, Finset.mem_univ m, (picked e).1⟩
      rw [ht (by simp [e])] at hlt
      simp at hlt
  have held : ∀ x, s.next x < n → ∃ w, s.held w = some x := by
    intro x hx
    by_contra! h
    unfold pick at stop
    have hc := (List.find?_eq_none.mp stop) x (by simp)
    simp [hx, h] at hc
  constructor
  · have hv : vac s = ∅ := by
      by_contra h
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have he : s.held v = none := (Finset.mem_filter.mp hv).2
      have hl : ∀ x, s.next x < n := by
        intro x
        by_contra! hx
        have hu := g.used x (p.manRank x v)
          (lt_of_lt_of_le (p.manRank x v).isLt hx)
        simpa [he] using hu
      choose f hf using fun x => held x (hl x)
      have hinj : Function.Injective f := by
        intro x y hxy
        exact Option.some.inj ((hf x).symm.trans (by rw [hxy, hf]))
      obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) v
      have hm := hf x
      rw [hx, he] at hm
      contradiction
    simp [hv]
  · intro x
    by_cases hx : s.next x < n
    · obtain ⟨w, hw⟩ := held x hx
      exact g.positive x w hw
    · have := x.isLt
      omega

noncomputable def H (k : ℕ) : ℝ := harmonic k

lemma Hstep (k : ℕ) (hk : 0 < k) :
    H k = H (k - 1) + (k : ℝ)⁻¹ := by
  cases k with
  | zero => omega
  | succ k => simp [H, harmonic, Finset.sum_range_succ]

noncomputable def pay (s : ProposalState n) (w : Fin n) : ℝ :=
  if w ∈ vac s then ((vac s).card : ℝ)⁻¹ else 0

noncomputable def potential (s : ProposalState n) : ℝ :=
  (∑ m, H (n - s.next m)) - H (vac s).card

noncomputable def fee (s : ProposalState n) (P : Priorities n)
    (m i j : Fin n) : ℝ :=
  if pick s = some m ∧ s.next m = i.val then
    (pay s ((P m).symm i) - pay s ((P m).symm j)) / ((n - i.val : ℕ) : ℝ)
  else 0

lemma pay_sum {p : Profile n} {s : ProposalState n} {m : Fin n}
    (g : Good p s) (e : pick s = some m) (i : Fin n) (hi : s.next m = i.val) :
    (∑ j ∈ Finset.Ici i, pay s ((p.manRank m).symm j)) = 1 := by
  have ha : (∑ j : Fin n, pay s ((p.manRank m).symm j)) = 1 := by
    rw [Equiv.sum_comp (p.manRank m).symm (pay s)]
    unfold pay
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun w => w ∈ vac s) = vac s := by
      ext w
      simp
    rw [he, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (active_vac g e).ne'
  rw [← ha]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hl : j < i := lt_of_not_ge (by simpa using hj)
  have hu := g.used m j (by rw [hi]; exact hl)
  simp [pay, vac, hu]

lemma vac_move (s : ProposalState n) (m w : Fin n) (b : Bool)
    (hb : s.held w = none → b = true) :
    H (vac s).card = H (vac (move s m w b)).card + pay s w := by
  have he : vac (move s m w b) = (vac s).erase w := by
    ext v
    by_cases hv : v = w
    · subst v
      by_cases h : s.held w = none
      · simp [vac, move, hb h]
      · cases b <;> simp [vac, move, h]
    · cases b <;> simp [vac, move, hv]
  rw [he]
  unfold pay
  by_cases hw : w ∈ vac s
  · rw [Finset.card_erase_of_mem hw, if_pos hw]
    exact Hstep _ (Finset.card_pos.mpr ⟨w, hw⟩)
  · have hh : (vac s).erase w = vac s := by
      ext v
      by_cases hv : v = w
      · simp [hv, hw]
      · simp [hv]
    simp [hh, hw]

lemma drift (p : Profile n) (s : ProposalState n) (g : Good p s) :
    potential (proposalStep p s) - potential s =
      ∑ m, ∑ i, ∑ j ∈ Finset.Ici i, fee s p.manRank m i j := by
  cases e : pick s with
  | none => simp [idle p e, fee, e]
  | some m =>
    let i : Fin n := ⟨s.next m, (picked e).1⟩
    let w := (p.manRank m).symm i
    let b := consent p.womanRank s m w
    have hb : s.held w = none → b = true := by
      intro h
      simp [b, consent, h]
    have hs := shift (fun k => H (n - k)) s m w b
    have hv := vac_move s m w b hb
    have hr := Hstep (n - s.next m) (Nat.sub_pos_of_lt (picked e).1)
    rw [show n - s.next m - 1 = n - (s.next m + 1) by omega] at hr
    have hn : ((n - i.val : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt i.isLt).ne'
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · have hkey : pick s = some m ∧ s.next m = i.val := ⟨e, rfl⟩
        simp only [fee, if_pos hkey]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, pay_sum g e i rfl,
          Finset.sum_const, nsmul_eq_mul, Fin.card_Ici, sub_div,
          mul_div_cancel_left₀ _ hn, one_div, step p e i rfl]
        change ((∑ x, H (n - (move s m w b).next x)) -
          H (vac (move s m w b)).card) -
          ((∑ x, H (n - s.next x)) - H (vac s).card) =
            pay s w - ((n - s.next m : ℕ) : ℝ)⁻¹
        linarith only [hs, hv, hr]
      · intro j _ hj
        have hne : s.next m ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [fee, hne]
    · intro x _ hx
      simp [fee, e, Ne.symm hx]

def twist (P : Priorities n) (m i j : Fin n) : Priorities n :=
  Function.update P m ((P m).trans (Equiv.swap i j))

lemma untwist (P : Priorities n) (m i j : Fin n) :
    twist (twist P m i j) m i j = P := by
  funext x
  by_cases hx : x = m
  · subst x
    ext w
    simp [twist]
  · simp [twist, hx]

lemma preserved (P Q : Priorities n) (m i j : Fin n) (hij : i ≤ j)
    (t : ℕ) (ht : (run ⟨P, Q⟩ t).next m ≤ i.val) :
    run ⟨twist P m i j, Q⟩ t = run ⟨P, Q⟩ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ]
    rw [run_succ] at ht
    generalize run ⟨P, Q⟩ t = s at ht ih ⊢
    cases e : pick s with
    | none =>
      rw [idle _ e] at ht
      rw [ih ht, idle _ e, idle _ e]
    | some x =>
      let k : Fin n := ⟨s.next x, (picked e).1⟩
      rw [step _ e k rfl] at ht
      by_cases hx : m = x
      · subst x
        simp only [move, Function.update_self] at ht
        rw [ih (Nat.le_of_succ_le ht), step _ e k rfl, step _ e k rfl]
        have hki : k < i := ht
        have hkj : k < j := lt_of_lt_of_le hki hij
        have he : (twist P m i j m).symm k = (P m).symm k := by
          simp [twist, Equiv.swap_apply_def, hki.ne, hkj.ne,
            Ne.symm hki.ne, Ne.symm hkj.ne]
        simp only [he]
      · simp [move, hx] at ht
        rw [ih ht, step _ e k rfl, step _ e k rfl]
        simp [twist, Ne.symm hx]

lemma cancel (Q : Priorities n) (t : ℕ) (m i j : Fin n) (hij : i ≤ j) :
    (∑ P : Priorities n, fee (run ⟨P, Q⟩ t) P m i j) = 0 := by
  let f := fun P : Priorities n => fee (run ⟨P, Q⟩ t) P m i j
  let E : Equiv.Perm (Priorities n) :=
    ⟨fun P => twist P m i j, fun P => twist P m i j,
      fun P => untwist P m i j, fun P => untwist P m i j⟩
  have aux (P : Priorities n) (h : (run ⟨P, Q⟩ t).next m ≤ i.val) :
      f (twist P m i j) = -f P := by
    unfold f
    rw [preserved P Q m i j hij t h]
    by_cases he : pick (run ⟨P, Q⟩ t) = some m ∧
        (run ⟨P, Q⟩ t).next m = i.val
    · simp only [fee, if_pos he]
      simp [twist, sub_div] <;> ring
    · simp only [fee, if_neg he, neg_zero]
  have hf (P : Priorities n) : f (twist P m i j) = -f P := by
    by_cases h : (run ⟨P, Q⟩ t).next m ≤ i.val
    · exact aux P h
    by_cases h' : (run ⟨twist P m i j, Q⟩ t).next m ≤ i.val
    · have h'' := aux (twist P m i j) h'
      rw [untwist] at h''
      linarith
    · have h₁ := (lt_of_not_ge h).ne'
      have h₂ := (lt_of_not_ge h').ne'
      simp [f, fee, h₁, h₂]
  have he := Equiv.sum_comp E f
  change (∑ P, f (twist P m i j)) = ∑ P, f P at he
  simp_rw [hf] at he
  rw [Finset.sum_neg_distrib] at he
  change (∑ P, f P) = 0
  linarith only [he]

lemma total (Q : Priorities n) (t : ℕ) :
    (∑ P : Priorities n, potential (run ⟨P, Q⟩ t)) =
      (Fintype.card (Priorities n) : ℝ) * ((n : ℝ) - 1) * H n := by
  induction t with
  | zero =>
    simp [potential, run, vac, nsmul_eq_mul]
    <;> ring
  | succ t ih =>
    rw [← ih, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ P : Priorities n, ∑ m, ∑ i, ∑ j ∈ Finset.Ici i,
          fee (run ⟨P, Q⟩ t) P m i j := by
        apply Finset.sum_congr rfl
        intro P _
        rw [run_succ]
        exact drift ⟨P, Q⟩ _ (run_good _ _)
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j hj
        exact cancel Q t m i j (Finset.mem_Ici.mp hj)

/-- The uniform harmonic residual identity for deferred acceptance. -/
theorem harmonic_residual (n : ℕ) (Q : Priorities n) :
    (∑ P : Priorities n, ∑ m,
      (harmonic (n - (StableMarriage.deferredAcceptance ⟨P, Q⟩).next m) : ℝ)) =
      (Fintype.card (Priorities n) : ℝ) * ((n : ℝ) - 1) * harmonic n := by
  calc
    _ = ∑ P : Priorities n, potential (run ⟨P, Q⟩ (n * n)) := by
      apply Finset.sum_congr rfl
      intro P _
      unfold potential
      rw [(finish ⟨P, Q⟩).1]
      have hz : H 0 = 0 := by simp [H, harmonic]
      rw [hz, sub_zero]
      <;> rfl
    _ = _ := total Q (n * n)

lemma harmonic_ratio (k a : ℕ) (h : k ≤ a) :
    (k : ℝ) * H a ≤ (a : ℝ) * H k := by
  induction a, h using Nat.le_induction with
  | base => exact le_rfl
  | succ a ha ih =>
    have hb : (k : ℝ) * ((a : ℝ) + 1)⁻¹ ≤ H k := by
      have hs : H k = ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹ := by
        simp [H, harmonic]
      rw [hs]
      calc
        _ = ∑ _i ∈ Finset.range k, ((a : ℝ) + 1)⁻¹ := by
          simp [nsmul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : (i : ℝ) ≤ a := by
            exact_mod_cast (Finset.mem_range.mp hi).le.trans ha
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have ht := Hstep (a + 1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ht
    rw [ht, Nat.cast_succ]
    linarith

lemma expectedProposals_lower_estimates (n : ℕ) (hn : 1 ≤ n)
    (Q : Priorities n) :
    (n : ℝ) ≤ expectedProposals Q ∧
    ((n : ℝ) ^ 2 - expectedProposals Q) * (harmonic (n - 1) : ℝ) ≤
      ((n : ℝ) - 1) ^ 2 * (harmonic n : ℝ) := by
  letI : Nonempty (Priorities n) := ⟨fun _ => Equiv.refl _⟩
  have hc : 0 < (Fintype.card (Priorities n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hp (P : Priorities n) :
      (n : ℝ) ≤ (numProposals ⟨P, Q⟩ : ℝ) ∧
      ((n : ℝ) ^ 2 - (numProposals ⟨P, Q⟩ : ℝ)) * H (n - 1) ≤
        ((n : ℝ) - 1) *
          ∑ m, H (n - (deferredAcceptance ⟨P, Q⟩).next m) := by
    let s := deferredAcceptance ⟨P, Q⟩
    have g : Good ⟨P, Q⟩ s := run_good _ (n * n)
    have hs : ∀ m, 1 ≤ s.next m := (finish ⟨P, Q⟩).2
    constructor
    · have hsum : (∑ _m : Fin n, 1) ≤ ∑ m, s.next m :=
        Finset.sum_le_sum (fun m _ => hs m)
      have hnat : n ≤ numProposals ⟨P, Q⟩ := by
        simpa [numProposals, s] using hsum
      exact_mod_cast hnat
    · have hterm (m : Fin n) :
          ((n : ℝ) - (s.next m : ℝ)) * H (n - 1) ≤
            ((n : ℝ) - 1) * H (n - s.next m) := by
        have h := harmonic_ratio (n - s.next m) (n - 1)
          (Nat.sub_le_sub_left (hs m) n)
        rw [Nat.cast_sub (g.bound m), Nat.cast_sub hn, Nat.cast_one] at h
        exact h
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hterm m)
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      unfold numProposals
      rw [Nat.cast_sum, sq]
      exact hsum
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun P _ => (hp P).1)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun P _ => (hp P).2)
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at h₂
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  have hr := harmonic_residual n Q
  change (∑ P : Priorities n, ∑ m,
    H (n - (deferredAcceptance ⟨P, Q⟩).next m)) =
      (Fintype.card (Priorities n) : ℝ) * ((n : ℝ) - 1) * H n at hr
  rw [hr] at h₂
  unfold expectedProposals
  constructor
  · apply (le_div_iff₀ hc).mpr
    linarith only [h₁]
  · change ((n : ℝ) ^ 2 -
        (∑ P : Priorities n, (numProposals ⟨P, Q⟩ : ℝ)) /
          (Fintype.card (Priorities n) : ℝ)) * H (n - 1) ≤
        ((n : ℝ) - 1) ^ 2 * H n
    field_simp
    linarith only [h₂]

lemma harmonic_cost_bound (n r : ℕ) (hr : r ≤ n) :
    (r : ℝ) ≤ (n : ℝ) * (H n - H (n - r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ n := by omega
    have hk : 0 < n - r := by omega
    have hk' : 0 < ((n - r : ℕ) : ℝ) := by
      exact_mod_cast hk
    have hle : ((n - r : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n r
    have hone : (1 : ℝ) ≤
        (n : ℝ) * ((n - r : ℕ) : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hk').mpr (by simpa using hle)
    have hs := Hstep (n - r) hk
    rw [show n - r - 1 = n - (r + 1) by omega] at hs
    have hm := congrArg (fun x : ℝ => (n : ℝ) * x) hs
    rw [Nat.cast_succ]
    linarith only [ih hr', hone, hm]

lemma proposals_cost_bound (p : Profile n) :
    (numProposals p : ℝ) ≤
      (n : ℝ) * ((n : ℝ) * H n -
        ∑ m, H (n - (deferredAcceptance p).next m)) := by
  have g : Good p (deferredAcceptance p) := run_good p (n * n)
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun m _ => harmonic_cost_bound n
      ((deferredAcceptance p).next m) (g.bound m))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  unfold numProposals
  rw [Nat.cast_sum]
  exact hs

/-- The uniform coupon-collector upper bound for arbitrary priorities. -/
theorem expectedProposals_upper (n : ℕ) (Q : Priorities n) :
    expectedProposals Q ≤ (n : ℝ) * (harmonic n : ℝ) := by
  letI : Nonempty (Priorities n) := ⟨fun _ => Equiv.refl _⟩
  have hc : 0 < (Fintype.card (Priorities n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun P : Priorities n => fun _ => proposals_cost_bound ⟨P, Q⟩)
  have hr := harmonic_residual n Q
  change (∑ P : Priorities n, ∑ m,
    H (n - (deferredAcceptance ⟨P, Q⟩).next m)) =
      (Fintype.card (Priorities n) : ℝ) * ((n : ℝ) - 1) * H n at hr
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hr,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold expectedProposals
  apply (div_le_iff₀ hc).mpr
  change (∑ P : Priorities n, (numProposals ⟨P, Q⟩ : ℝ)) ≤
    (n : ℝ) * H n * (Fintype.card (Priorities n) : ℝ)
  exact hs.trans (le_of_eq (by ring))

/-- Universal lower and upper bounds for the expected proposal count. -/
theorem expectedProposals_bounds (n : ℕ) (hn : 1 ≤ n)
    (Q : Priorities n) :
    (n : ℝ) ≤ expectedProposals Q ∧
      expectedProposals Q ≤ (n : ℝ) * (harmonic n : ℝ) := by
  exact ⟨(expectedProposals_lower_estimates n hn Q).1,
    expectedProposals_upper n Q⟩

noncomputable def excess (p : Profile n) : ℝ :=
  ((n : ℝ) + 1) *
    ((n : ℝ) * H n -
      ∑ m, H (n - (deferredAcceptance p).next m)) -
    (numProposals p : ℝ)

lemma excess_sum (Q : Priorities n) :
    (∑ P : Priorities n, excess ⟨P, Q⟩) =
      (Fintype.card (Priorities n) : ℝ) *
        (((n : ℝ) + 1) * H n) -
      ∑ P : Priorities n, (numProposals ⟨P, Q⟩ : ℝ) := by
  have hr := harmonic_residual n Q
  change (∑ P : Priorities n, ∑ m,
    H (n - (deferredAcceptance ⟨P, Q⟩).next m)) =
      (Fintype.card (Priorities n) : ℝ) * ((n : ℝ) - 1) * H n at hr
  unfold excess
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hr, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

lemma minimum_proposals_iff (Q : Priorities n) :
    ((n + 1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q) ↔
      (∑ P : Priorities n, excess ⟨P, Q⟩) ≤
        (Fintype.card (Priorities n) : ℝ) * n := by
  letI : Nonempty (Priorities n) := ⟨fun _ => Equiv.refl _⟩
  have hc : 0 < (Fintype.card (Priorities n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold expectedProposals
  rw [le_div_iff₀ hc, excess_sum]
  unfold H
  constructor <;> intro h <;> linarith only [h]

/-- Knuth's inequality for markets of size at most two. -/
theorem minimum_proposals_le_two (n : ℕ) (hn : 1 ≤ n) (Q : Priorities n)
    (h₂ : n ≤ 2) :
    (n + 1 : ℝ) * (harmonic n : ℝ) - n ≤ expectedProposals Q := by
  obtain ⟨ha, hb⟩ := expectedProposals_lower_estimates n hn Q
  interval_cases n <;>
    norm_num [harmonic, Finset.sum_range_succ] at ha hb ⊢ <;>
    linarith

end KnuthStableMarriage

module

public import Std

@[expose] public section

/-!
Cyclic lifting, Lemma 2. Finite vertex and edge enumerations use lists.
Each edge is given a fixed order without repeated endpoints. The proofs
are unaffected by duplicate listings of an edge. Only Lean Std is used.
-/

namespace CyclicLift

universe u v
variable {α : Type u} {β : Type v} {V : Type u} {N : Nat}
open scoped Classical

def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

theorem total_const (xs : List α) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    rw [ih, Nat.add_comm]

theorem total_plus (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem total_scale (xs : List α) (f : α → Nat) (n : Nat) :
    total xs (fun x => n * f x) = n * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem total_mono {xs : List α} {f g : α → Nat} (le : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (le x (by simp)) (ih (fun y hy => le y (by simp [hy])))

theorem total_congr {xs : List α} {f g : α → Nat} (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := congrArg List.sum (List.map_congr_left eq)

theorem total_flat (xs : List α) (f : α → List β) (w : β → Nat) :
    total (xs.flatMap f) w = total xs (fun x => total (f x) w) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append_nat,
      List.map_cons, List.sum_cons] at *
    rw [ih]

theorem total_hit {xs : List α} {C : α → Prop} (hit : ∃ x ∈ xs, C x) :
    1 ≤ total xs (fun x => bit (C x)) := by
  induction xs with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨y, mem, hy⟩ := hit
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [total, bit, hy]
    · have h := ih ⟨y, tail, hy⟩
      simp only [total, List.map_cons, List.sum_cons] at *
      omega

theorem nodup_image {xs : List α} {f : α → β} (inj : Function.Injective f)
    (nd : xs.Nodup) : (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp nd).imp (fun h eq => h (inj eq))

theorem nodup_preimage {xs : List α} {f : α → β} (nd : (xs.map f).Nodup) :
    xs.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at nd
  exact List.nodup_iff_pairwise_ne.mpr (nd.imp (fun h eq => h (congrArg f eq)))

theorem nodup_perm {xs ys : List α} (nx : xs.Nodup) (ny : ys.Nodup)
    (both : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun y hy => by have := (both y).mpr hy; simp at this)
    rw [eq]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nx
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨(both x).mp (by simp), ih tail (ny.erase _) ?_⟩
    intro y
    by_cases eq : y = x
    · subst y
      exact iff_of_false fresh ny.not_mem_erase
    · rw [List.mem_erase_of_ne eq, ← both, List.mem_cons]
      simp [eq]

theorem all_mem (x : Fin N) : x ∈ List.finRange N := by
  apply List.mem_iff_getElem.mpr
  exact ⟨x.val, by simp, by simp [List.getElem_finRange]⟩

theorem all_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [List.mem_map, Fin.succ_ne_zero],
      nodup_image (fun {_ _} eq => Fin.succ_inj.mp eq) ih⟩

theorem perm_of_inverse (f g : Fin N → Fin N) (left : ∀ x, g (f x) = x)
    (right : ∀ x, f (g x) = x) : ((List.finRange N).map f).Perm (List.finRange N) := by
  have inj : Function.Injective f := by
    intro x y eq
    rw [← left x, eq, left]
  apply nodup_perm (nodup_image inj (all_nodup N)) (all_nodup N)
  exact fun x => ⟨fun _ => all_mem x, fun _ => List.mem_map.mpr ⟨g x, all_mem _, right x⟩⟩

theorem add_assoc (x y z : Fin N) : x + y + z = x + (y + z) := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_comm (x y : Fin N) : x + y = y + x := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.add_comm]

section Nonzero
variable [NeZero N]

theorem add_neg (x : Fin N) : x + -x = 0 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.neg_def]
  simp only [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.mod_self, Fin.val_zero]

theorem neg_add (x : Fin N) : -x + x = 0 := by rw [add_comm, add_neg]

theorem cancel_left {x y z : Fin N} (eq : x + y = x + z) : y = z := by
  have e := congrArg (fun t => -x + t) eq
  simpa only [← add_assoc, neg_add, Fin.zero_add] using e

theorem neg_neg (x : Fin N) : - -x = x := cancel_left ((add_neg (-x)).trans (neg_add x).symm)

theorem perm_neg (n : Nat) [NeZero n] :
    ((List.finRange n).map (fun x => -x)).Perm (List.finRange n) :=
  perm_of_inverse _ (fun x => -x) neg_neg neg_neg

theorem perm_add (x : Fin N) :
    ((List.finRange N).map (fun t => t+x)).Perm (List.finRange N) := by
  apply perm_of_inverse _ (fun t => t + -x)
  · intro t; rw [add_assoc, add_neg, Fin.add_zero]
  · intro t; rw [add_assoc, neg_add, Fin.add_zero]

theorem residue_add (i j : Nat) : Fin.ofNat N i + Fin.ofNat N j = Fin.ofNat N (i+j) := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod]

end Nonzero

/-- Count the first m residues directly, without any assumption on m. -/
theorem prefix_size (n m : Nat) :
    total (List.finRange n) (fun t => bit (t.val < m)) = min m n := by
  induction n generalizing m with
  | zero => simp [total]
  | succ n ih =>
    cases m with
    | zero =>
      have z : (fun t : Fin (n+1) => bit (t.val < 0)) = fun _ => 0 := by
        funext t; simp [bit]
      rw [z, total_const, Nat.mul_zero, Nat.zero_min]
    | succ m =>
      rw [List.finRange_succ]
      have h := ih m
      simp only [total, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, Fin.val_zero, Fin.val_succ, Nat.succ_lt_succ_iff] at *
      rw [h, show bit (0 < m+1) = 1 by simp [bit]]
      omega

/-- Capped or not, the interval from t contains zero iff the least
nonnegative residue of −t is shorter than its length. -/
def selects (a : V → Nat) (p : V × Fin N) : Prop := (-p.2).val < a p.1

noncomputable def copies (C : V × Fin N → Prop) (v : V) : Nat :=
  total (List.finRange N) (fun t => bit (C (v,t)))

section Nonzero
variable [NeZero N]

theorem contains_zero (a : V → Nat) (p : V × Fin N) :
    selects a p ↔ ∃ i : Nat, i < a p.1 ∧ p.2 + Fin.ofNat N i = 0 := by
  constructor
  · intro h
    exact ⟨(-p.2).val, h, by rw [Fin.ofNat_val_eq_self, add_neg]⟩
  · rintro ⟨i, hi, hit⟩
    have eq := cancel_left (hit.trans (add_neg p.2).symm)
    unfold selects
    rw [← eq, Fin.val_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem selected_cost (a : V → Nat) (v : V) :
    copies (N := N) (selects a) v = min (a v) N := by
  have perm := ((perm_neg N).map (fun t => bit (t.val < a v))).sum_nat
  rw [List.map_map] at perm
  exact perm.trans (prefix_size N (a v))

/-- The tail's starting residue is advanced by the preceding label. -/
def liftEdge (a : V → Nat) : List V → Fin N → List (V × Fin N)
  | [], _ => []
  | v :: vs, t => (v,t) :: liftEdge a vs (t + Fin.ofNat N (a v))

theorem projection (a : V → Nat) (e : List V) (t : Fin N) :
    (liftEdge a e t).map Prod.fst = e := by
  induction e generalizing t with
  | nil => rfl
  | cons v vs ih => simp only [liftEdge, List.map_cons, ih]

/-- Distinct shifts of a nonempty edge give distinct underlying sets.
Even containment of one lifted edge in another forces equal shifts. -/
theorem distinct_shifts (a : V → Nat) (e : List V) (nd : e.Nodup) (ne : e ≠ [])
    (t s : Fin N) (sub : liftEdge a e t ⊆ liftEdge a e s) : t = s := by
  cases e with
  | nil => exact False.elim (ne rfl)
  | cons v vs =>
    have first : (v,t) ∈ liftEdge a (v :: vs) s := sub (by simp [liftEdge])
    rw [liftEdge, List.mem_cons] at first
    rcases first with head | tail
    · exact congrArg Prod.snd head
    · have mem := (List.mem_map (f := Prod.fst)).mpr ⟨(v,t), tail, rfl⟩
      rw [projection] at mem
      exact False.elim ((List.nodup_cons.mp nd).1 mem)

/-- The lifted intervals cover every one of the first Σ a_v offsets,
including all the intermediate wraparounds and zero labels. -/
theorem concatenate (a : V → Nat) (e : List V) (t : Fin N) (j : Nat)
    (lt : j < total e a) :
    ∃ p ∈ liftEdge a e t, ∃ i : Nat, i < a p.1 ∧
      p.2 + Fin.ofNat N i = t + Fin.ofNat N j := by
  induction e generalizing t j with
  | nil => simp [total] at lt
  | cons v vs ih =>
    by_cases head : j < a v
    · exact ⟨(v,t), by simp [liftEdge], j, head, rfl⟩
    · have rem : j - a v < total vs a := by
        simp only [total, List.map_cons, List.sum_cons] at lt ⊢
        omega
      obtain ⟨p, mem, i, hi, eq⟩ := ih (t + Fin.ofNat N (a v)) (j - a v) rem
      rw [add_assoc, residue_add, Nat.add_sub_of_le (by omega)] at eq
      exact ⟨p, List.mem_cons_of_mem _ mem, i, hi, eq⟩

theorem zero_hit (a : V → Nat) (e : List V) (t : Fin N) (enough : N ≤ total e a) :
    ∃ p ∈ liftEdge a e t, selects a p := by
  obtain ⟨p, mem, i, hi, eq⟩ := concatenate a e t (-t).val
    (Nat.lt_of_lt_of_le (-t).isLt enough)
  rw [Fin.ofNat_val_eq_self, add_neg] at eq
  exact ⟨p, mem, (contains_zero a p).mpr ⟨i, hi, eq⟩⟩

/-- Each endpoint contributes all N copies exactly once as the base shift
ranges over Fin N. The identity holds for arbitrary natural weights. -/
theorem all_shifts (a : V → Nat) (e : List V) (w : V × Fin N → Nat) :
    total (List.finRange N) (fun t => total (liftEdge a e t) w) =
    total e (fun v => total (List.finRange N) (fun t => w (v,t))) := by
  induction e with
  | nil =>
    have eq : (fun t : Fin N => total (liftEdge a [] t) w) = fun _ => 0 := rfl
    rw [eq, total_const]
    simp [total]
  | cons v vs ih =>
    let f := fun t : Fin N => total (liftEdge a vs t) w
    have perm := ((perm_add (Fin.ofNat N (a v))).map f).sum_nat
    rw [List.map_map] at perm
    have rot : total (List.finRange N) (fun t => f (t + Fin.ofNat N (a v))) =
        total (List.finRange N) f := perm
    have split : (fun t : Fin N => total (liftEdge a (v :: vs) t) w) =
        fun t => w (v,t) + f (t + Fin.ofNat N (a v)) := rfl
    rw [split, total_plus, rot]
    unfold f
    rw [ih]
    rfl

theorem copies_lower (a : V → Nat) (C : V × Fin N → Prop) (e : List V)
    (hit : ∀ t : Fin N, ∃ p ∈ liftEdge a e t, C p) :
    N ≤ total e (copies C) := by
  have bound := total_mono (xs := List.finRange N) (f := fun _ => 1)
    (g := fun t => total (liftEdge a e t) (fun p => bit (C p)))
    (fun t _ => total_hit (hit t))
  rw [total_const, List.length_finRange, Nat.mul_one, all_shifts] at bound
  exact bound

end Nonzero

/-- A finite hypergraph with no empty edge. Vertices outside the edges
are allowed, and every edge is represented by its chosen ordering. -/
structure Hypergraph (V : Type u) where
  vertices : List V
  nodup : vertices.Nodup
  complete : ∀ v, v ∈ vertices
  edges : List (List V)
  existsEdge : ∃ e, e ∈ edges
  distinct : ∀ e ∈ edges, e.Nodup
  inhabited : ∀ e ∈ edges, e ≠ []

def fibreList (n : Nat) (v : V) := (List.finRange n).map (fun t => (v,t))

theorem fibre_nodup (n : Nat) {vs : List V} (nd : vs.Nodup) :
    (vs.flatMap (fibreList n)).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_image (fun {_ _} eq => congrArg Prod.snd eq) (all_nodup n), ih tail, ?_⟩
    intro p hp q hq eq
    obtain ⟨x, _, px⟩ := List.mem_map.mp hp
    obtain ⟨u, mem, h⟩ := List.mem_flatMap.mp hq
    obtain ⟨y, _, qy⟩ := List.mem_map.mp h
    have same : v = u := congrArg Prod.fst (px.trans (eq.trans qy.symm))
    exact fresh (same.symm ▸ mem)

def rotate (g : Fin N) (p : V × Fin N) : V × Fin N := (p.1, g + p.2)

def Invariant (C : V × Fin N → Prop) : Prop :=
  ∀ g : Fin N, ∀ p, C (rotate g p) ↔ C p

def pull (Q : V → Prop) (p : V × Fin N) : Prop := Q p.1

theorem invariant_pull (Q : V → Prop) : Invariant (N := N) (pull Q) :=
  fun _ _ => Iff.rfl

def Uniform (F : Hypergraph V) (k : Nat) : Prop := ∀ e ∈ F.edges, e.length = k

def Partite (F : Hypergraph V) (part : V → β) : Prop :=
  ∀ e ∈ F.edges, (e.map part).Nodup

def Cover (F : Hypergraph V) (C : V → Prop) : Prop :=
  ∀ e ∈ F.edges, ∃ v ∈ e, C v

def Feasible (F : Hypergraph V) (n : Nat) (a : V → Nat) : Prop :=
  ∀ e ∈ F.edges, n ≤ total e a

noncomputable def cost (F : Hypergraph V) (C : V → Prop) : Nat :=
  total F.vertices (fun v => bit (C v))

section Nonzero
variable [NeZero N]

/-- Construct the new graph from all N shifts of each ordered base edge. -/
def liftGraph (F : Hypergraph V) (N : Nat) [NeZero N] (a : V → Nat) :
    Hypergraph (V × Fin N) where
  vertices := F.vertices.flatMap (fibreList N)
  nodup := fibre_nodup N F.nodup
  complete := by
    rintro ⟨v, t⟩
    exact List.mem_flatMap.mpr ⟨v, F.complete v,
      List.mem_map.mpr ⟨t, all_mem _, rfl⟩⟩
  edges := F.edges.flatMap (fun e => (List.finRange N).map (liftEdge a e))
  existsEdge := by
    obtain ⟨e, he⟩ := F.existsEdge
    exact ⟨liftEdge a e (0 : Fin N), List.mem_flatMap.mpr
      ⟨e, he, List.mem_map.mpr ⟨0, all_mem _, rfl⟩⟩⟩
  distinct := by
    intro d hd
    obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
    apply nodup_preimage (f := Prod.fst)
    rw [projection]
    exact F.distinct e he
  inhabited := by
    intro d hd
    obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
    intro empty
    exact F.inhabited e he ((projection a e t).symm.trans (by rw [empty]; rfl))

theorem edge_iff {F : Hypergraph V} {a : V → Nat} {d : List (V × Fin N)} :
    d ∈ (liftGraph F N a).edges ↔
      ∃ e ∈ F.edges, ∃ t : Fin N, liftEdge a e t = d := by
  constructor
  · intro hd
    obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp hd
    obtain ⟨t, _, eq⟩ := List.mem_map.mp mem
    exact ⟨e, he, t, eq⟩
  · rintro ⟨e, he, t, rfl⟩
    exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨t, all_mem _, rfl⟩⟩

theorem lift_uniform {F : Hypergraph V} (a : V → Nat) {k : Nat}
    (uniform : Uniform F k) : Uniform (liftGraph F N a) k := by
  intro d hd
  obtain ⟨e, he, t, rfl⟩ := edge_iff.mp hd
  have len := congrArg List.length (projection a e t)
  rw [List.length_map] at len
  exact len.trans (uniform e he)

theorem lift_partite {F : Hypergraph V} (a : V → Nat) {part : V → β}
    (parts : Partite F part) : Partite (liftGraph F N a) (part ∘ Prod.fst) := by
  intro d hd
  obtain ⟨e, he, t, rfl⟩ := edge_iff.mp hd
  rw [← List.map_map, projection]
  exact parts e he

omit [NeZero N] in
theorem preserve_parts (part : V → β) (g : Fin N) (p : V × Fin N) :
    (part ∘ Prod.fst) (rotate g p) = (part ∘ Prod.fst) p := rfl

theorem rotate_zero (p : V × Fin N) : rotate 0 p = p := by
  simp [rotate, Fin.zero_add]

omit [NeZero N] in
theorem rotate_add (g h : Fin N) (p : V × Fin N) :
    rotate (g+h) p = rotate g (rotate h p) := by
  simp only [rotate, add_assoc]

theorem rotate_free (g : Fin N) (p : V × Fin N) (fix : rotate g p = p) : g = 0 := by
  have eq : g + p.2 = p.2 := congrArg Prod.snd fix
  exact cancel_left ((add_comm p.2 g).trans (eq.trans (Fin.add_zero _).symm))

theorem rotate_lift (a : V → Nat) (e : List V) (g t : Fin N) :
    (liftEdge a e t).map (rotate g) = liftEdge a e (g+t) := by
  induction e generalizing t with
  | nil => rfl
  | cons v vs ih =>
    simp only [liftEdge, List.map_cons, ih, add_assoc, rotate]

/-- Membership is preserved in both directions, for every group element. -/
theorem automorphism (F : Hypergraph V) (a : V → Nat) (g : Fin N)
    (d : List (V × Fin N)) :
    d.map (rotate g) ∈ (liftGraph F N a).edges ↔ d ∈ (liftGraph F N a).edges := by
  have forward : ∀ h : Fin N, ∀ D ∈ (liftGraph F N a).edges,
      D.map (rotate h) ∈ (liftGraph F N a).edges := by
    intro h D hd
    obtain ⟨e, he, t, rfl⟩ := edge_iff.mp hd
    exact edge_iff.mpr ⟨e, he, h+t, (rotate_lift _ _ _ _).symm⟩
  refine ⟨?_, forward g d⟩
  intro hit
  have back := forward (-g) _ hit
  have id : (rotate (-g) ∘ rotate g : V × Fin N → V × Fin N) = _root_.id := by
    funext p
    rw [Function.comp_apply, ← rotate_add, neg_add, rotate_zero]
    rfl
  rwa [List.map_map, id, List.map_id] at back

/-- Explicitly identify the cyclic generator with residue 1. -/
def repeatOne (N : Nat) [NeZero N] : Nat → Fin N
  | 0 => 0
  | k+1 => repeatOne N k + Fin.ofNat N 1

theorem generated_by_one (x : Fin N) : repeatOne N x.val = x := by
  have formula : ∀ i, repeatOne N i = Fin.ofNat N i := by
    intro i
    induction i with
    | zero => rw [repeatOne, Fin.ofNat_zero]
    | succ i ih => rw [repeatOne, ih, residue_add]
  rw [formula, Fin.ofNat_val_eq_self]

end Nonzero

/-! Genuine minima. A nonempty family of natural costs has a least
element even when the feasible labels themselves are unbounded. -/

theorem least (P : α → Prop) (w : α → Nat) (ok : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w x ≤ w y := by
  obtain ⟨x, hx⟩ := ok
  induction fuel : w x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases smaller : ∃ y, P y ∧ w y < n
    · obtain ⟨y, hy, lt⟩ := smaller
      exact ih (w y) lt y hy rfl
    · refine ⟨x, hx, fun y hy => ?_⟩
      exact Nat.le_of_not_lt (fun lt => smaller ⟨y, hy, Nat.lt_of_lt_of_eq lt fuel⟩)

noncomputable def minimum (P : α → Prop) (w : α → Nat) (ok : ∃ x, P x) : Nat :=
  w (Classical.choose (least P w ok))

theorem minimum_spec (P : α → Prop) (w : α → Nat) (ok : ∃ x, P x) :
    (∃ x, P x ∧ w x = minimum P w ok) ∧ (∀ x, P x → minimum P w ok ≤ w x) := by
  obtain ⟨h, min⟩ := Classical.choose_spec (least P w ok)
  exact ⟨⟨_, h, rfl⟩, min⟩

theorem covered (F : Hypergraph V) : Cover F (fun _ => True) := by
  intro e he
  obtain ⟨x, h⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr (F.inhabited e he))
  exact ⟨x, h, trivial⟩

theorem feasible_const (F : Hypergraph V) (n : Nat) : Feasible F n (fun _ => n) := by
  intro e he
  rw [total_const]
  have le := Nat.mul_le_mul_right n (List.length_pos_iff.mpr (F.inhabited e he))
  rwa [Nat.one_mul] at le

def FixedCover (L : Hypergraph (V × Fin N)) (C : V × Fin N → Prop) : Prop :=
  Cover L C ∧ Invariant C

theorem fixed_all (L : Hypergraph (V × Fin N)) : FixedCover L (fun _ => True) :=
  ⟨covered L, fun _ _ => Iff.rfl⟩

noncomputable def tau (F : Hypergraph V) : Nat :=
  minimum (Cover F) (cost F) ⟨_, covered F⟩

noncomputable def tauN (F : Hypergraph V) (n : Nat) : Nat :=
  minimum (Feasible F n) (total F.vertices) ⟨_, feasible_const F n⟩

noncomputable def tauFixed (L : Hypergraph (V × Fin N)) : Nat :=
  minimum (FixedCover L) (cost L) ⟨_, fixed_all L⟩

theorem tau_spec (F : Hypergraph V) :
    (∃ C, Cover F C ∧ cost F C = tau F) ∧ (∀ C, Cover F C → tau F ≤ cost F C) :=
  minimum_spec _ _ _

theorem tauN_spec (F : Hypergraph V) (n : Nat) :
    (∃ a, Feasible F n a ∧ total F.vertices a = tauN F n) ∧
      (∀ a, Feasible F n a → tauN F n ≤ total F.vertices a) :=
  minimum_spec _ _ _

theorem tauFixed_spec (L : Hypergraph (V × Fin N)) :
    (∃ C, FixedCover L C ∧ cost L C = tauFixed L) ∧
      (∀ C, FixedCover L C → tauFixed L ≤ cost L C) :=
  minimum_spec _ _ _

theorem cap_bound (e : List V) (n : Nat) (a : V → Nat) :
    min (total e a) n ≤ total e (fun v => min (a v) n) := by
  induction e with
  | nil => simp [total]
  | cons v vs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem capped_optimal (F : Hypergraph V) (n : Nat) :
    ∃ a, Feasible F n a ∧ (∀ v, a v ≤ n) ∧ total F.vertices a = tauN F n := by
  obtain ⟨a, feasible, optimal⟩ := (tauN_spec F n).1
  have capped : Feasible F n (fun v => min (a v) n) := by
    intro e he
    have h := cap_bound e n a
    rwa [Nat.min_eq_right (feasible e he)] at h
  refine ⟨_, capped, fun _ => Nat.min_le_right _ _, Nat.le_antisymm ?_
    ((tauN_spec F n).2 _ capped)⟩
  rw [← optimal]
  exact total_mono (fun _ _ => Nat.min_le_left _ _)

section Nonzero
variable [NeZero N]

theorem cost_decomposition (F : Hypergraph V) (a : V → Nat) (C : V × Fin N → Prop) :
    cost (liftGraph F N a) C = total F.vertices (copies C) := by
  change total (F.vertices.flatMap (fibreList N)) (fun p => bit (C p)) = _
  rw [total_flat]
  apply total_congr
  intro v _
  simp only [total, fibreList, List.map_map, Function.comp_def, copies]

/-- The interval cover has precisely the label cost for capped labels. -/
theorem zero_cost (F : Hypergraph V) (a : V → Nat) (cap : ∀ v, a v ≤ N) :
    cost (liftGraph F N a) (selects a) = total F.vertices a := by
  rw [cost_decomposition]
  exact total_congr (fun v _ => (selected_cost a v).trans (Nat.min_eq_left (cap v)))

theorem zero_cover {F : Hypergraph V} {a : V → Nat} (feasible : Feasible F N a) :
    Cover (liftGraph F N a) (selects a) := by
  intro d mem
  obtain ⟨e, he, t, rfl⟩ := edge_iff.mp mem
  exact zero_hit a e t (feasible e he)

/-- The lower bound holds even if the labels defining the shifts are
infeasible. It uses only the full set of translates of every base edge. -/
theorem projected_feasible {F : Hypergraph V} {a : V → Nat}
    {C : V × Fin N → Prop} (cov : Cover (liftGraph F N a) C) :
    Feasible F N (copies C) := by
  intro e he
  exact copies_lower a C e (fun t => cov _ (edge_iff.mpr ⟨e, he, t, rfl⟩))

theorem tau_lower (F : Hypergraph V) (a : V → Nat) :
    tauN F N ≤ tau (liftGraph F N a) := by
  obtain ⟨C, cover, eq⟩ := (tau_spec (liftGraph F N a)).1
  rw [← eq, cost_decomposition]
  exact (tauN_spec F N).2 _ (projected_feasible cover)

theorem tau_identity (F : Hypergraph V) (a : V → Nat) (feasible : Feasible F N a)
    (cap : ∀ v, a v ≤ N) (optimal : total F.vertices a = tauN F N) :
    tau (liftGraph F N a) = tauN F N := by
  apply Nat.le_antisymm _ (tau_lower F a)
  have upper := (tau_spec (liftGraph F N a)).2 _ (zero_cover feasible)
  rwa [zero_cost F a cap, optimal] at upper

theorem pull_cost (F : Hypergraph V) (a : V → Nat) (Q : V → Prop) :
    cost (liftGraph F N a) (pull Q) = N * cost F Q := by
  rw [cost_decomposition]
  unfold cost
  rw [← total_scale]
  apply total_congr
  intro v _
  change total (List.finRange N) (fun _ => bit (Q v)) = N * bit (Q v)
  rw [total_const, List.length_finRange]

theorem pull_cover_iff (F : Hypergraph V) (a : V → Nat) (Q : V → Prop) :
    Cover (liftGraph F N a) (pull Q) ↔ Cover F Q := by
  constructor
  · intro up e he
    obtain ⟨p, mem, hp⟩ := up _ (edge_iff.mpr ⟨e, he, (0 : Fin N), rfl⟩)
    refine ⟨p.1, ?_, hp⟩
    have h := (List.mem_map (f := Prod.fst)).mpr ⟨p, mem, rfl⟩
    rwa [projection] at h
  · intro base d hd
    obtain ⟨e, he, t, rfl⟩ := edge_iff.mp hd
    obtain ⟨v, mem, q⟩ := base e he
    have lifted : v ∈ (liftEdge a e t).map Prod.fst := by rwa [projection]
    obtain ⟨p, mp, eq⟩ := List.mem_map.mp lifted
    exact ⟨p, mp, show Q p.1 from eq.symm ▸ q⟩

/-- Every invariant cover is exactly a union of fibres above a base cover. -/
theorem fixed_iff (F : Hypergraph V) (a : V → Nat) (C : V × Fin N → Prop) :
    FixedCover (liftGraph F N a) C ↔ ∃ Q, Cover F Q ∧ C = pull Q := by
  constructor
  · rintro ⟨cov, inv⟩
    let Q := fun v => C (v, 0)
    have eq : C = pull Q := by
      funext p
      apply propext
      have iff := inv p.2 (p.1, 0)
      simpa only [rotate, Fin.add_zero, Q, pull] using iff
    rw [eq] at cov
    exact ⟨Q, (pull_cover_iff F a Q).mp cov, eq⟩
  · rintro ⟨Q, cover, rfl⟩
    exact ⟨(pull_cover_iff F a Q).mpr cover, invariant_pull Q⟩

theorem tauFixed_identity (F : Hypergraph V) (a : V → Nat) :
    tauFixed (liftGraph F N a) = N * tau F := by
  apply Nat.le_antisymm
  · obtain ⟨Q, cover, eq⟩ := (tau_spec F).1
    have up := (tauFixed_spec (liftGraph F N a)).2 (pull Q)
      ((fixed_iff F a (pull Q)).mpr ⟨Q, cover, rfl⟩)
    rwa [pull_cost, eq] at up
  · obtain ⟨C, cover, eq⟩ := (tauFixed_spec (liftGraph F N a)).1
    obtain ⟨Q, base, rfl⟩ := (fixed_iff F a C).mp cover
    rw [← eq, pull_cost]
    exact Nat.mul_le_mul_left N ((tau_spec F).2 Q base)

def FreeCyclic (L : Hypergraph (V × Fin N)) : Prop :=
  (∀ t : Fin N, repeatOne N t.val = t) ∧
  (∀ p : V × Fin N, rotate 0 p = p) ∧
  (∀ g h : Fin N, ∀ p : V × Fin N, rotate (g+h) p = rotate g (rotate h p)) ∧
  (∀ g : Fin N, ∀ p : V × Fin N, rotate g p = p → g = 0) ∧
  (∀ g : Fin N, ∀ d, d.map (rotate g) ∈ L.edges ↔ d ∈ L.edges)

theorem free_cyclic (F : Hypergraph V) (a : V → Nat) :
    FreeCyclic (liftGraph F N a) :=
  ⟨generated_by_one, rotate_zero, rotate_add, rotate_free, automorphism F a⟩

/-- Lemma 2 holds for every positive N. The selected graph, its free
cyclic action and both numerical minima are internal to the proof. -/
theorem cycle (F : Hypergraph V) :
    ∃ L : Hypergraph (V × Fin N), FreeCyclic L ∧
      tau L = tauN F N ∧ tauFixed L = N * tau F ∧
      (∀ k, Uniform F k → Uniform L k) ∧
      (∀ (I : Type v) (part : V → I), Partite F part →
        Partite L (part ∘ Prod.fst) ∧
        ∀ g : Fin N, ∀ p : V × Fin N, part (rotate g p).1 = part p.1) := by
  obtain ⟨a, feasible, cap, optimal⟩ := capped_optimal F N
  exact ⟨liftGraph F N a, free_cyclic F a, tau_identity F a feasible cap optimal,
    tauFixed_identity F a, fun _ unif => lift_uniform a unif,
    fun _ part parts => ⟨lift_partite a parts, preserve_parts part⟩⟩

end Nonzero

end CyclicLift

end

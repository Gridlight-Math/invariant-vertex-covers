module

public import Std

@[expose] public section

namespace CyclicLift

universe u v
variable {α : Type u} {β : Type v} {V : Type u} {N : Nat}
open scoped Classical

/-- Sum the natural weights of the list entries, counting repetitions. -/
def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

/-- The indicator of a proposition, equal to one when it holds and zero otherwise. -/
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

theorem total_const (xs : List α) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    rw [ih, Nat.add_comm]

/-- A finite hypergraph with at least one edge. Each edge is a nonempty list
    of distinct vertices. Isolated vertices and repeated edge listings are allowed. -/
structure Hypergraph (V : Type u) where
  vertices : List V
  nodup : vertices.Nodup
  complete : ∀ v, v ∈ vertices
  edges : List (List V)
  existsEdge : ∃ e, e ∈ edges
  distinct : ∀ e ∈ edges, e.Nodup
  inhabited : ∀ e ∈ edges, e ≠ []

/-- Translate the second coordinate by addition modulo N and keep the first fixed. -/
def rotate (g : Fin N) (p : V × Fin N) : V × Fin N := (p.1, g + p.2)

/-- Membership in C is unchanged by every cyclic translation of every vertex. -/
def Invariant (C : V × Fin N → Prop) : Prop :=
  ∀ g : Fin N, ∀ p, C (rotate g p) ↔ C p

/-- Every listed edge has exactly k vertices. -/
def Uniform (F : Hypergraph V) (k : Nat) : Prop := ∀ e ∈ F.edges, e.length = k

/-- Within each edge, no two vertices lie in the same part. Parts may be empty. -/
def Partite (F : Hypergraph V) (part : V → β) : Prop :=
  ∀ e ∈ F.edges, (e.map part).Nodup

/-- Every edge contains at least one vertex satisfying C. -/
def Cover (F : Hypergraph V) (C : V → Prop) : Prop :=
  ∀ e ∈ F.edges, ∃ v ∈ e, C v

/-- The sum of the natural labels on each edge is at least n. Labels have no upper bound. -/
def Feasible (F : Hypergraph V) (n : Nat) (a : V → Nat) : Prop :=
  ∀ e ∈ F.edges, n ≤ total e a

/-- Count the vertices satisfying C, using the complete enumeration without repetition. -/
noncomputable def cost (F : Hypergraph V) (C : V → Prop) : Nat :=
  total F.vertices (fun v => bit (C v))

section Nonzero
variable [NeZero N]

/-- Explicitly identify the cyclic generator with residue 1. -/
def repeatOne (N : Nat) [NeZero N] : Nat → Fin N
  | 0 => 0
  | k+1 => repeatOne N k + Fin.ofNat N 1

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

/-- The least value of w on the nonempty family of all x satisfying P. -/
noncomputable def minimum (P : α → Prop) (w : α → Nat) (ok : ∃ x, P x) : Nat :=
  w (Classical.choose (least P w ok))

theorem covered (F : Hypergraph V) : Cover F (fun _ => True) := by
  intro e he
  obtain ⟨x, h⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr (F.inhabited e he))
  exact ⟨x, h, trivial⟩

theorem feasible_const (F : Hypergraph V) (n : Nat) : Feasible F n (fun _ => n) := by
  intro e he
  rw [total_const]
  have le := Nat.mul_le_mul_right n (List.length_pos_iff.mpr (F.inhabited e he))
  rwa [Nat.one_mul] at le

/-- A cover preserved by all translations of the cyclic coordinate. -/
def FixedCover (L : Hypergraph (V × Fin N)) (C : V × Fin N → Prop) : Prop :=
  Cover L C ∧ Invariant C

theorem fixed_all (L : Hypergraph (V × Fin N)) : FixedCover L (fun _ => True) :=
  ⟨covered L, fun _ _ => Iff.rfl⟩

/-- Minimum cardinality of a cover of F. -/
noncomputable def tau (F : Hypergraph V) : Nat :=
  minimum (Cover F) (cost F) ⟨_, covered F⟩

/-- Minimum total vertex weight over all natural labels meeting demand n on every edge. -/
noncomputable def tauN (F : Hypergraph V) (n : Nat) : Nat :=
  minimum (Feasible F n) (total F.vertices) ⟨_, feasible_const F n⟩

/-- Minimum cardinality of a cover invariant under every cyclic translation. -/
noncomputable def tauFixed (L : Hypergraph (V × Fin N)) : Nat :=
  minimum (FixedCover L) (cost L) ⟨_, fixed_all L⟩

section Nonzero
variable [NeZero N]

/-- The unit step generates Fin N. Translations act freely on vertices and preserve
    membership in the edge list in both directions, respecting each edge’s ordering. -/
def FreeCyclic (L : Hypergraph (V × Fin N)) : Prop :=
  (∀ t : Fin N, repeatOne N t.val = t) ∧
  (∀ p : V × Fin N, rotate 0 p = p) ∧
  (∀ g h : Fin N, ∀ p : V × Fin N, rotate (g+h) p = rotate g (rotate h p)) ∧
  (∀ g : Fin N, ∀ p : V × Fin N, rotate g p = p → g = 0) ∧
  (∀ g : Fin N, ∀ d, d.map (rotate g) ∈ L.edges ↔ d ∈ L.edges)

end Nonzero

end CyclicLift

namespace GeneralMinimum

/-- For positive r, the ceiling of 2(N − 1)/r with natural subtraction in N − 1. -/
def width (r N : Nat) : Nat := (2*(N-1)+(r-1))/r

/-- The numerator parameter B, computed with natural subtraction before adding one. -/
def bound (r N s : Nat) : Nat := r*s-N+1

end GeneralMinimum

namespace Sharp

open CyclicLift

open scoped Classical

variable {r N s B w : Nat} {full : Bool}

/-- A vertex is a pair consisting of one of r parts and one of w slots in that part. -/
abbrev Cell (r w : Nat) := Fin r × Fin w

/-- The label in column j is max(s − j, 0), independently of the part. -/
def label (s : Nat) (p : Cell r w) := s - p.2.val

/-- Total weight of r rows of labels s, s − 1, …, 1, with any extra slots labeled zero. -/
def W₀ (r s : Nat) := r*s*(s+1)/2

/-- Each part has B slots in full mode and s in the other mode. -/
def slots (full : Bool) (s B : Nat) : Nat := if full then B else s

/-- The base graph has the specified size, feasible labels and cover bounds.
    Full mode also requires every edge to have size r. -/
structure BaseBounds (F : Hypergraph (Cell r w)) (N s B : Nat) (full : Bool) : Prop where
  partite : Partite F Prod.fst
  uniform : full = true → Uniform F r
  size : F.vertices.length = r*w
  labels : Feasible F N (label s)
  weight : total F.vertices (label s) = W₀ r s
  lower : B ≤ tau F
  upper : tauN F N ≤ W₀ r s

end Sharp

namespace Upper
open CyclicLift
open scoped Classical

universe u v
variable {V : Type u} {G : Type v} {r N : Nat}
variable {F : Hypergraph V} {part : V → Fin r}

/-- G is given by any duplicate-free enumeration of all its elements.
    The action need not be faithful. Edge preservation is up to order. -/
structure Action (G : Type v) (F : Hypergraph V) (part : V → Fin r) (N : Nat) where
  elems : List G
  complete : ∀ g, g ∈ elems
  nodup : elems.Nodup
  order : elems.length = N
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul : ∀ x, mul (inv x) x = one
  mul_inv : ∀ x, mul x (inv x) = one
  act : G → V → V
  identity : ∀ x, act one x = x
  compose : ∀ g h x, act (mul g h) x = act g (act h x)
  preserve : ∀ g x, part (act g x) = part x
  edges : ∀ g e, e ∈ F.edges → ∃ e' ∈ F.edges, (e.map (act g)).Perm e'

namespace Action
variable (A : Action G F part N)

/-- All elements of the acting group preserve membership in C at every vertex. -/
def Stable (C : V → Prop) := ∀ g x, C (A.act g x) ↔ C x
/-- A cover whose vertex set is preserved by the entire group. -/
def StableCover (C : V → Prop) := Cover F C ∧ A.Stable C

theorem stable_all : A.StableCover (fun _ => True) :=
  ⟨covered F,fun _ _ => Iff.rfl⟩

/-- Minimum cardinality among the covers stable under A. -/
noncomputable def tauG := minimum A.StableCover (cost F) ⟨_,A.stable_all⟩

end Action

open GeneralMinimum (width bound)

variable {s B : Nat}

/-- For every r-partite F and demand N in the stated range, bound the cover number
    by the minimum total weight for demand N, after clearing the denominator. -/
theorem ordinary_scaled (parts : Partite F part) (hr : 3 ≤ r) (hn : 2 ≤ N)
    (hs : s = width r N) (hb : B = bound r N s) :
    tau F * (r*s*(s+1)) ≤ 2*B*tauN F N := by sorry

/-- For every part-preserving action of a group of order N, bound the least size of
    a stable cover in terms of the ordinary cover number. -/
theorem invariant_scaled (A : Action G F part N) (parts : Partite F part)
    (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N) (hb : B = bound r N s) :
    A.tauG * (r*s*(s+1)) ≤ 2*N*B*tau F := by sorry

/-- For every admissible r and N and each mode, there exist a base graph F and
    a graph L with a free cyclic action attaining the respective bounds. Full mode
    requires both graphs to be r-uniform. No girth condition is imposed. -/
theorem sharp_attained (r N : Nat) (hr : 3 ≤ r) (hn : 2 ≤ N) (full : Bool) :
    let s := width r N
    let B := bound r N s
    let w := Sharp.slots full s B
    letI : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn)⟩
    ∃ F : Hypergraph (Sharp.Cell r w),
      Sharp.BaseBounds F N s B full ∧ tau F = B ∧ tauN F N = Sharp.W₀ r s ∧
      0 < tauN F N ∧ N*tau F * (r*s*(s+1)) = 2*N*B*tauN F N ∧
      ∃ L : Hypergraph (Sharp.Cell r w × Fin N),
        FreeCyclic L ∧ Partite L (fun p => p.1.1) ∧ (full = true → Uniform L r) ∧
        L.vertices.length = r*N*w ∧ tau L = Sharp.W₀ r s ∧ 0 < tau L ∧
        ∃ A : Action (Fin N) L (fun p => p.1.1) N,
          A.act = rotate ∧ A.tauG = tauFixed L ∧ A.tauG = N*B ∧
          A.tauG * (r*s*(s+1)) = 2*N*B*tau L := by sorry

end Upper

end

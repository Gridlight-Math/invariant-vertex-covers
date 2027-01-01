module

public import Cycle
public import Mix
public import General
public import Sharp

@[expose] public section

/- General upper bounds. The hypergraph, feasibility, and cover minima
   are exactly those of CyclicLift. Threshold laws come from Mix. -/
namespace Upper
open CyclicLift
open scoped Classical

universe u v
variable {V : Type u} {G : Type v} {r N : Nat}
variable {F : Hypergraph V} {part : V → Fin r}

theorem total_sub {α : Type u} {xs ys : List α} (f : α → Nat)
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : total xs f ≤ total ys f := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have p : (x :: ys.erase x).Perm ys :=
      List.cons_perm_iff_perm_erase.mpr ⟨sub x List.mem_cons_self,List.Perm.refl _⟩
    have u := ih (ys := ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := by intro eq; subst y; exact fresh hy
      rw [List.mem_erase_of_ne ne]
      exact sub y (List.mem_cons_of_mem _ hy))
    have eq : total (x :: ys.erase x) f = total ys f := (p.map f).sum_nat
    rw [← eq]
    exact Nat.add_le_add_left u (f x)

theorem total_interchange {α : Type u} {β : Type v} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [total_const,Nat.mul_zero]
  | cons x xs ih =>
    change total ys (f x) + total xs (fun a => total ys (f a)) =
      total ys (fun y => f x y + total xs (fun a => f a y))
    rw [ih,total_plus]

theorem thresholds_total (n : Nat) (T : Mix.Tuple) :
    Mix.hits n Mix.index T = (total (List.range n) T : Int) := by
  unfold Mix.hits Mix.index
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Mix.total,ih,List.range_succ]
    simp [total]

theorem edge_le (parts : Partite F part) (e : List V) (he : e ∈ F.edges)
    (T : Mix.Tuple) : total e (fun v => T (part v).val) ≤ total (List.range r) T := by
  have nd : ((e.map part).map Fin.val).Nodup :=
    nodup_image (fun {_ _} eq => Fin.ext eq) (parts e he)
  have sub : ∀ x ∈ (e.map part).map Fin.val, x ∈ List.range r := by
    intro x h
    obtain ⟨k,_,eq⟩ := List.mem_map.mp h
    rw [← eq,List.mem_range]
    exact k.isLt
  simpa only [total,List.map_map,Function.comp_def] using total_sub T nd sub

def chooseSet (part : V → Fin r) (a : V → Nat) (T : Mix.Tuple) (v : V) : Prop :=
  T (part v).val < a v

theorem rounded_cover (parts : Partite F part) (hn : 1 ≤ N) {a : V → Nat}
    (feasible : Feasible F N a) {T : Mix.Tuple}
    (legal : Mix.hits r Mix.index T = ((N-1:Nat):Int)) : Cover F (chooseSet part a T) := by
  intro e he
  apply Classical.byContradiction
  intro miss
  have le : total e a ≤ total e (fun v => T (part v).val) :=
    total_mono (fun v hv => Nat.le_of_not_lt (fun lt => miss ⟨v,hv,lt⟩))
  have s := edge_le parts e he T
  have k := feasible e he
  rw [thresholds_total] at legal
  omega

theorem weight_eq (xs : List V) (a : V → Nat) : Mix.weight xs a = (total xs a : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Mix.weight,ih]
    simp [total]

theorem rounded_eq (xs : List V) (part : V → Fin r) (a : V → Nat) (T : Mix.Tuple) :
    Mix.rounded xs part a T = (total xs (fun v => bit (chooseSet part a T v)) : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Mix.rounded,ih]
    by_cases e : T (part x).val < a x <;>
      simp [total,bit,chooseSet,Mix.test,Mix.above,e]

theorem round_cost (F : Hypergraph V) (part : V → Fin r) (a : V → Nat) (T : Mix.Tuple) :
    Mix.rounded F.vertices part a T = (cost F (chooseSet part a T) : Int) :=
  rounded_eq _ _ _ _

theorem ordinary_any (parts : Partite F part) (hr : 2 ≤ r) (hn : 1 ≤ N)
    {a : V → Nat} (feasible : Feasible F N a) :
    Mix.Q r N * tau F ≤ Mix.P r N * (total F.vertices a : Int) := by
  let L := Mix.mixture r N hr
  rw [← weight_eq]
  apply L.bound hr F.vertices part a
  intro T ht
  rw [round_cost]
  exact Int.ofNat_le.mpr ((tau_spec F).2 _ (rounded_cover parts hn feasible (L.legal T ht)))

theorem ordinary_upper (parts : Partite F part) (hr : 2 ≤ r) (hn : 1 ≤ N) :
    Mix.Q r N * tau F ≤ Mix.P r N * (tauN F N : Int) := by
  obtain ⟨a,ha,e⟩ := (tauN_spec F N).1
  rw [← e]
  exact ordinary_any parts hr hn ha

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

def Stable (C : V → Prop) := ∀ g x, C (A.act g x) ↔ C x
def StableCover (C : V → Prop) := Cover F C ∧ A.Stable C

theorem stable_all : A.StableCover (fun _ => True) :=
  ⟨covered F,fun _ _ => Iff.rfl⟩

noncomputable def tauG := minimum A.StableCover (cost F) ⟨_,A.stable_all⟩

theorem tauG_spec :
    (∃ C, A.StableCover C ∧ cost F C = A.tauG) ∧
    (∀ C, A.StableCover C → A.tauG ≤ cost F C) :=
  minimum_spec _ _ _

theorem right_inverse (x g : G) : A.mul (A.mul x g) (A.inv g) = x := by
  rw [A.assoc,A.mul_inv,A.mul_one]

theorem right_perm (g : G) : (A.elems.map (fun k => A.mul k g)).Perm A.elems := by
  have inj : Function.Injective (fun k => A.mul k g) := by
    intro x y eq
    change A.mul x g = A.mul y g at eq
    rw [← A.right_inverse x g,eq,A.right_inverse]
  apply nodup_perm (nodup_image inj A.nodup) A.nodup
  intro x
  refine ⟨fun _ => A.complete _,fun _ => List.mem_map.mpr ⟨A.mul x (A.inv g), A.complete _,?_⟩⟩
  rw [A.assoc,A.inv_mul,A.mul_one]

theorem perm_vertices (g : G) : (F.vertices.map (A.act g)).Perm F.vertices := by
  have inj : Function.Injective (A.act g) := by
    intro x y eq
    have e := congrArg (A.act (A.inv g)) eq
    rwa [← A.compose,← A.compose,A.inv_mul,A.identity,A.identity] at e
  apply nodup_perm (nodup_image inj F.nodup) F.nodup
  intro x
  refine ⟨fun _ => F.complete _,fun _ => List.mem_map.mpr ⟨A.act (A.inv g) x,F.complete _,?_⟩⟩
  rw [← A.compose,A.mul_inv,A.identity]

/-- Count group elements, including all elements in a kernel. Reading
    membership of g·v in X uses the inverse translate of X. -/
noncomputable def labels (X : V → Prop) (x : V) :=
  total A.elems (fun g => bit (X (A.act g x)))

theorem labels_stable (X : V → Prop) (g : G) (x : V) :
    A.labels X (A.act g x) = A.labels X x := by
  have e := ((A.right_perm g).map (fun k => bit (X (A.act k x)))).sum_nat
  simpa only [labels,total,List.map_map,Function.comp_def,A.compose] using e

theorem labels_weight (X : V → Prop) : total F.vertices (A.labels X) = N * cost F X := by
  unfold labels
  rw [total_interchange F.vertices A.elems (fun x g => bit (X (A.act g x)))]
  have e : ∀ g ∈ A.elems, total F.vertices (fun x => bit (X (A.act g x))) = cost F X := by
    intro g _
    have s := ((A.perm_vertices g).map (fun v => bit (X v))).sum_nat
    simpa only [cost,total,List.map_map,Function.comp_def] using s
  rw [total_congr e,total_const,A.order]

theorem translated_cover (X : V → Prop) (cov : Cover F X) (g : G) :
    Cover F (fun v => X (A.act g v)) := by
  intro e he
  obtain ⟨e',he',p⟩ := A.edges g e he
  obtain ⟨w,hw,xw⟩ := cov e' he'
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (p.mem_iff.mpr hw)
  refine ⟨v,hv,?_⟩
  change X (A.act g v)
  rwa [eq]

theorem labels_feasible {X : V → Prop} (cov : Cover F X) : Feasible F N (A.labels X) := by
  intro e he
  unfold labels
  rw [total_interchange e A.elems (fun x g => bit (X (A.act g x)))]
  have a : total A.elems (fun _ => 1) = N := by rw [total_const,A.order,Nat.mul_one]
  conv => lhs; rw [← a]
  exact total_mono (fun g _ => total_hit (A.translated_cover X cov g e he))

theorem choose_stable (X : V → Prop) (T : Mix.Tuple) :
    A.Stable (chooseSet part (A.labels X) T) := by
  intro g x
  unfold chooseSet
  rw [A.preserve,A.labels_stable]

theorem stable_round {X : V → Prop} (cov : Cover F X) (parts : Partite F part)
    (hn : 1 ≤ N) {T : Mix.Tuple} (legal : Mix.hits r Mix.index T = ((N-1:Nat):Int)) :
    A.StableCover (chooseSet part (A.labels X) T) :=
  ⟨rounded_cover parts hn (A.labels_feasible cov) legal,A.choose_stable X T⟩

theorem invariant_any (parts : Partite F part) (hr : 2 ≤ r) (hn : 1 ≤ N)
    {X : V → Prop} (cov : Cover F X) :
    Mix.Q r N * A.tauG ≤ (N:Int) * Mix.P r N * cost F X := by
  let L := Mix.mixture r N hr
  have lower : ∀ T, L.bag.Has T →
      (A.tauG:Int) ≤ Mix.rounded F.vertices part (A.labels X) T := by
    intro T ht
    rw [round_cost]
    exact Int.ofNat_le.mpr (A.tauG_spec.2 _ (A.stable_round cov parts hn (L.legal _ ht)))
  have u := L.bound hr _ _ _ _ lower
  rw [weight_eq,A.labels_weight,Int.natCast_mul,← Int.mul_assoc,Int.mul_comm (Mix.P r N)] at u
  exact u

theorem invariant_upper (parts : Partite F part) (hr : 2 ≤ r) (hn : 1 ≤ N) :
    Mix.Q r N * A.tauG ≤ (N:Int) * Mix.P r N * tau F := by
  obtain ⟨X,cov,e⟩ := (tau_spec F).1
  rw [← e]
  exact A.invariant_any parts hr hn cov

end Action

open GeneralMinimum (width bound width_bounds cap_bounds ceilingCap)

variable {s B : Nat}

theorem width_cases (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N) :
    Mix.width r N = s ∨ (Mix.width r N = s+1 ∧ r*s = 2*(N-1)) := by
  have cap := cap_bounds hr hn hs
  have ident : ceilingCap r N = Mix.width r N := by
    unfold ceilingCap Mix.width
    rw [Nat.add_comm]
  rw [ident] at cap
  have e := Nat.mod_add_div (2*(N-1)) r
  have m := Nat.mod_lt (2*(N-1)) (show 0<r by omega)
  have sl : s ≤ Mix.width r N := by
    rw [hs,width,Mix.width,Nat.div_le_iff_le_mul (by omega),Nat.mul_comm _ r,
      Nat.mul_add,Nat.mul_one]
    omega
  omega

/-- Equivalent numerators after replacing the d formula with s and B.
    In particular this proves the divisible case d=s+1. -/
theorem coefficient (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N) (hb : B = bound r N s) :
    ((r*s*(s+1) : Nat) : Int) * Mix.P r N = Mix.Q r N * ((2*B : Nat) : Int) := by
  have enough := (width_bounds hr hn hs).2.2.2.1
  have eb : (B:Int) = (r:Int)*s - ((N-1:Nat):Int) := by
    rw [hb,bound,← Int.natCast_mul]
    omega
  rw [Mix.P_formula r N (by omega)]
  unfold Mix.Q Mix.den
  rcases width_cases hr hn hs with same | ⟨next,div⟩
  · rw [same]
    simp only [Int.natCast_mul,Int.natCast_succ,eb]
    grind
  · rw [next]
    have d := congrArg (fun n : Nat => (n:Int)) div
    simp only [Int.natCast_mul,Int.natCast_succ,eb] at d ⊢
    grind

theorem rescale (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N) (hb : B = bound r N s)
    (x y : Nat) (le : Mix.Q r N * x ≤ Mix.P r N * y) :
    x * (r*s*(s+1)) ≤ 2*B*y := by
  let c : Int := ((r*s*(s+1):Nat):Int)
  have eq := coefficient hr hn hs hb
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul (2*B)]
  apply Int.le_of_mul_le_mul_left _ (Mix.posQ r N (by omega))
  calc
    _ = c * (Mix.Q r N * x) := by unfold c; ac_rfl
    _ ≤ c * (Mix.P r N * y) := Int.mul_le_mul_of_nonneg_left le (by unfold c; omega)
    _ = _ := by unfold c; rw [← Int.mul_assoc,eq,Int.mul_assoc]

theorem ordinary_scaled (parts : Partite F part) (hr : 3 ≤ r) (hn : 2 ≤ N)
    (hs : s = width r N) (hb : B = bound r N s) :
    tau F * (r*s*(s+1)) ≤ 2*B*tauN F N :=
  rescale hr hn hs hb _ _ (ordinary_upper parts (by omega) (by omega))

theorem invariant_scaled (A : Action G F part N) (parts : Partite F part)
    (hr : 3 ≤ r) (hn : 2 ≤ N) (hs : s = width r N) (hb : B = bound r N s) :
    A.tauG * (r*s*(s+1)) ≤ 2*N*B*tau F := by
  have le := A.invariant_upper parts (by omega) (by omega)
  have le' : Mix.Q r N * A.tauG ≤ Mix.P r N * ((N*tau F:Nat):Int) := by
    rw [Int.natCast_mul,← Int.mul_assoc,Int.mul_comm (Mix.P r N)]
    exact le
  rw [show 2*N*B*tau F = 2*B*(N*tau F) by ac_rfl]
  exact rescale hr hn hs hb _ _ le'

theorem rounding {w : Nat} {F : Hypergraph (Sharp.Cell r w)}
    (parts : Partite F Prod.fst) (hr : 3 ≤ r) (hn : 2 ≤ N)
    (hs : s = width r N) (hb : B = bound r N s) : Sharp.Rounding F N s B :=
  ordinary_scaled parts hr hn hs hb

/-- Specialize the order-N action to the free cyclic lift, using the
    same coverage minimum as for arbitrary finite groups. -/
def cyclic [NeZero N] (L : Hypergraph (V × Fin N)) (p : V → Fin r) (h : FreeCyclic L) :
    Action (Fin N) L (fun v => p v.1) N where
  elems := List.finRange N
  complete := all_mem
  nodup := all_nodup N
  order := List.length_finRange
  mul := (· + ·)
  one := 0
  inv := fun g => -g
  assoc := CyclicLift.add_assoc
  one_mul := Fin.zero_add
  mul_one := Fin.add_zero
  inv_mul := CyclicLift.neg_add
  mul_inv := CyclicLift.add_neg
  act := rotate
  identity := h.2.1
  compose := h.2.2.1
  preserve := fun _ _ => rfl
  edges := fun g e he => ⟨_,(h.2.2.2.2 g e).mpr he,List.Perm.refl _⟩

theorem cyclic_tau [NeZero N] (L : Hypergraph (V × Fin N)) (p : V → Fin r)
    (h : FreeCyclic L) : (cyclic L p h).tauG = tauFixed L := by
  apply Nat.le_antisymm
  · obtain ⟨C,hc,hc'⟩ := (tauFixed_spec L).1
    rw [← hc']
    exact (cyclic L p h).tauG_spec.2 C hc
  · obtain ⟨C,hc,hc'⟩ := (cyclic L p h).tauG_spec.1
    rw [← hc']
    exact (tauFixed_spec L).2 C hc

/-- In both construction modes, the two upper bounds are attained.
    The ordinary rounding inequality is proved above and is not an input.
    No girth conclusion is asserted here. -/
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
          A.tauG * (r*s*(s+1)) = 2*N*B*tau L := by
  let s := width r N
  let B := bound r N s
  let w := Sharp.slots full s B
  letI : NeZero N := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn)⟩
  obtain ⟨F,hF,L,hL⟩ := Sharp.all_parameters r N hr hn full
  have round : Sharp.Rounding F N s B := rounding hF.partite hr hn rfl rfl
  obtain ⟨ex,ey,ez,et,pos,ratio⟩ := hL.sharp round
  let A : Action (Fin N) L (fun p => p.1.1) N := cyclic L Prod.fst hL.action
  have same : A.tauG = tauFixed L := cyclic_tau L Prod.fst hL.action
  refine ⟨F,hF,ex,ey,?_,?_,L,hL.action,hL.partite,hL.uniform,hL.size,ez,pos,
    A,rfl,same,same.trans et,?_⟩
  · rwa [← hL.ordinary]
  · rw [← hL.invariant,← hL.ordinary]
    exact ratio
  · rw [same]
    exact ratio

end Upper

end

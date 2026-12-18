module
prelude
public import LinialDigraph.Assign
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
def legal (D : Arc V) : Arc (Option V)
 | some u, some v => u = v ∨ D u v
 | _,_ => True
def toll (s : Nat) : Option V → Option V → Nat
 | none, some _ => s
 | some u, some v => if u = v then 1 else 0
 | _,_ => 0
def slots (U : List V) (j : Nat) := replicate j none ++ U.map some
def dist (a b : V → Int) := fun x => a x - b x
structure Labels (U : List V) (D : Arc V) (m : Nat) (a b : V → Int) : Prop where
  up : ∀ x ∈ U, a x ≤ m
  low : ∀ x ∈ U, 0 ≤ b x
  diff : ∀ x ∈ U, a x - b x ≤ 1
  edge : ∀ x ∈ U, ∀ y ∈ U, D x y → a y ≤ b x
theorem sumSlots (p : Option V → Int) (j : Nat) (U : List V) :
    sumI (slots U j) p = (j : Int) * p none + sumI U (fun x => p (some x)) := by
  induction j with
  | zero => simp [slots,sumMap]
  | succ j ih =>
    change p none + sumI (slots U j) p = _
    rw [ih,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
theorem someSlot (j) {x : V} (hx : x ∈ U) : some x ∈ slots U j := by simp [slots,hx]
theorem noneSlot {j : Nat} (hj : 0 < j) : none ∈ slots U j := by
  cases j <;> simp_all [slots,replicate_succ]
theorem many {M : Mat (Option V)} {j} (h : feasible (legal D) (slots U j) M)
    (big : U.length < j) : (none,none) ∈ M := by
  let f : Option V → Int := fun x => if x = none then 1 else 0
  let g : Option V → Int := fun x => if x = none then 0 else 1
  have z : sumI U (fun _ => 0) = 0 := by clear h big;induction U <;> simp_all only [sumNil,sumCons,Int.zero_add]
  have u : sumI U (fun _ => 1) = U.length := by
    clear h big z;induction U <;> simp_all <;> omega
  apply Classical.byContradiction;intro hn
  have e : sumI (rows M) f ≤ sumI (cols M) g := by
    rw [sumMap,sumMap]
    apply sumMono
    rintro ⟨x,y⟩ hm
    cases x <;> cases y <;> simp_all [f,g]
  rw [sumPerm h.1,sumPerm h.2.1,sumSlots,sumSlots] at e
  simp [f,g,z,u] at e
  omega
theorem labelExists {j s : Nat} {M : Mat (Option V)} (hl : loopless D) (hj : 0 < j)
    (o : cheapest (legal D) (toll s) (slots U j) M) :
    ∃ (d : Nat) (a b : V → Int), (U.length < j → d = 0) ∧ Labels U D (s+d) a b ∧
      sumI U (dist a b) = cost (toll s) M + (j : Int) * d := by
  obtain ⟨p,hp⟩ := prices o
  let p' := fun x => p x - p none
  let f := fun r => if e : ∃ x, (r,x) ∈ M then p' e.choose - toll s r e.choose else (0 : Int)
  have t (r x) (e : (r,x) ∈ M) : f r = p' x - toll s r x := by
    have ex : ∃ y, (r,y) ∈ M := ⟨x,e⟩
    simp only [f,dite_eq_left ex,p']
    have h1 := hp r x e _ (o.1.2.2 _ _ ex.choose_spec)
    have h2 := hp _ _ ex.choose_spec _ (o.1.2.2 _ _ e)
    omega
  have bd (r) (hr : r ∈ slots U j) (x) (hx : legal D r x) : p' x - toll s r x ≤ f r := by
    obtain ⟨⟨r',y⟩,hy,ee⟩ := mem_map.mp (o.1.1.symm.subset hr)
    change r' = r at ee;subst r'
    rw [t r y hy];unfold p';have := hp _ _ hy _ hx;omega
  have dn : 0 ≤ f none := by simpa [p',toll] using bd none (noneSlot hj) none trivial
  refine ⟨(f none).toNat, fun x => p' (some x),fun x => f (some x), ?_,?_,?_⟩
  · intro big;rw [t _ _ (many o.1 big)];simp [p',toll]
  · constructor
    · intro x hx
      have h := bd none (noneSlot hj) (some x) trivial
      simp only [toll] at h;omega
    · intro x hx;simpa [toll,p'] using bd (some x) (someSlot j hx) none trivial
    · intro x hx;have h := bd (some x) (someSlot j hx) (some x) (.inl rfl)
      simp [toll] at h;omega
    · intro x hx y _ e
      have h := bd (some x) (someSlot j hx) (some y) (.inr e)
      simpa [toll,show x ≠ y by intro he;subst y;exact hl x e] using h
  · have eq : cost (toll s) M = sumI (cols M) p' - sumI (rows M) f := by
      rw [sumMap,sumMap,←sumSub]
      apply sumEq
      rintro ⟨r,x⟩ h
      simp only [t r x h];omega
    rw [sumPerm o.1.1,sumPerm o.1.2.1,sumSlots,sumSlots,show p' none = 0 by simp [p']] at eq
    unfold dist
    rw [sumSub,Int.toNat_of_nonneg dn];omega
end Linial

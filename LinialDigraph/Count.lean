module
prelude
public import LinialDigraph.Level
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
def bit (i : Nat) (x : Int) : Int := if (i : Int) < x then 1 else 0
theorem bits (m : Nat) (v : Int) :
    sumI (range m) (fun i => bit i v) = min (m : Int) (max 0 v) := by
  induction m with
  | zero => simp;omega
  | succ m ih =>
    rw [range_succ,sumAppend,ih,sumCons,sumNil]
    unfold bit;split <;> omega
theorem sumPlus (l : List V) (f g : V → Int) :
    sumI l (fun x => f x + g x) = sumI l f + sumI l g := by
  induction l <;> simp_all only [sumCons,sumNil] <;> omega
theorem sumZero (l : List V) : sumI l (fun _ => 0) = 0 := by induction l <;> simp_all
theorem exchange {W : Type} (u : List V) (v : List W) (f : V → W → Int) :
    sumI u (fun x => sumI v (f x)) = sumI v (fun y => sumI u (fun x => f x y)) := by
  induction v with
  | nil => simp [sumZero]
  | cons y v ih => simp only [sumCons];rw [sumPlus,ih]
theorem stepCount (u : List V) (a b : V → Int) (i : Nat) :
    sumI u (fun x => bit i (a x) - bit i (b x)) =
      ((sub u (selected a b i)).length : Int) - (sub u (debit a b i)).length := by
  induction u with
  | nil => simp [sub]
  | cons x l ih =>
    rw [sumCons,ih]
    by_cases ha : (i : Int) < a x <;> by_cases hb : (i : Int) < b x <;>
      simp [bit,sub,selected,debit,ha,hb,show b x ≤ i ↔ ¬(i : Int) < b x by omega,show a x ≤ i ↔ ¬(i : Int) < a x by omega] <;> omega

theorem massMap {W : Type} (l : List W) (f : W → List V) :
    ((l.map f).flatten.length : Int) = sumI l (fun i => (f i).length) := by
  induction l <;> simp_all

theorem levels (F : Forest U D) (n : U.Nodup) {a b : V → Int} {m}
    (h : Labels U (keep F) m a b) : ∃ P, pack U (fun p => stable D p ∧ stable F.anc p) P ∧
    P.length = m ∧ sumI U (dist a b) ≤ P.flatten.length := by
  let f := level F a b
  refine ⟨(range m).map f, ⟨?_,?_,?_⟩,by simp,?_⟩
  · apply pairwise_flatten.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_map.mp hp
      exact n.sublist (sublist ..)
    · apply pairwise_map.mpr
      refine (pairwise_lt_range (n:=m)).imp ?_
      intro i j lt x hx y hy e;subst y
      have d := h.diff _ (msub.mp hx).1
      obtain ⟨_,hi⟩ := (msub.mp hx).2.1
      obtain ⟨_,hj⟩ := (msub.mp hy).2.1
      have := (msub.mp hx).2.1.1;omega
  · intro x hx
    obtain ⟨p,hp,hx⟩ := mem_flatten.mp hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact (msub.mp hx).1
  · intro p hp;obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact levelStable h i
  · let w := fun x i => bit i (a x) - bit i (b x)
    have le : sumI U (dist a b) ≤ sumI U (fun x => sumI (range m) (w x)) := by
      apply sumMono
      intro x hx
      unfold w dist
      rw [sumSub,bits,bits]
      have := h.up _ hx;have := h.low _ hx;omega
    rw [exchange U (range m) w] at le
    rw [massMap]
    apply Int.le_trans le
    apply sumMono
    intro i _
    unfold w f
    rw [stepCount]
    have := levelBound n h i;omega
end Linial

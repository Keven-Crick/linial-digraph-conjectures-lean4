module
prelude
public import LinialDigraph.Paths
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
def selected (a b : V → Int) (i : Nat) (x : V) := b x ≤ i ∧ (i : Int) < a x
def debit (a b : V → Int) (i : Nat) (x : V) := a x ≤ i ∧ (i : Int) < b x
def bottom (F : Forest U D) (a b : V → Int) (i : Nat) (x : V) :=
  selected a b i x ∧ ¬∃ y, F.anc x y ∧ selected a b i y
def level (F : Forest U D) (a b : V → Int) (i : Nat) := sub U (bottom F a b i)
variable {F : Forest U D} {a b : V → Int} {m : Nat}
theorem keepLt (F : Forest U D) (x) (hx : x ∈ U) (y) (hy : y ∈ U)
    (e : keep F x y) : F.fin y < F.fin x := (F.back x hx y hy e.1).resolve_right e.2
theorem fork (F : Forest U D) {x y z} (hx : F.anc x z) (hy : F.anc y z)
    (lt : F.fin y < F.fin x) : F.anc x y :=
  F.interval hx (F.down hy).1 (F.down hy).2.2 lt
theorem top {p : V → Prop} (l : List V) (f : V → Nat) (h : ∃ x ∈ l, p x) :
    ∃ x ∈ l, p x ∧ ∀ y ∈ l, p y → f y ≤ f x := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : ∃ y ∈ l, p y
    · obtain ⟨y,hy,hp,hm⟩ := ih e
      by_cases z : p x ∧ f y < f x
      · exact ⟨x,by simp,z.1,by intro t ht hh; rcases mem_cons.mp ht with rfl|hl;omega;have := hm _ hl hh;omega⟩
      · exact ⟨y,mem_cons_of_mem _ hy,hp,by
          intro t ht hh;rcases mem_cons.mp ht with rfl|hl
          · exact Nat.le_of_not_gt fun u => z ⟨hh,u⟩
          · exact hm _ hl hh⟩
    · obtain ⟨y,hy,hp⟩ := h
      rcases mem_cons.mp hy with rfl|hy
      · exact ⟨_,by simp,hp,by intro t ht hh; rcases mem_cons.mp ht with rfl|hl;omega;exact (e ⟨_,hl,hh⟩).elim⟩
      · exact (e ⟨_,hy,hp⟩).elim

theorem levelStable (h : Labels U (keep F) m a b) (i) :
    stable D (level F a b i) ∧ stable F.anc (level F a b i) := by
  have st : stable F.anc (level F a b i) := by
    intro x hx y hy e
    exact (msub.mp hx).2.2 ⟨y,e,(msub.mp hy).2.1⟩
  refine ⟨?_,st⟩
  intro x hx y hy e
  have d := h.edge x (msub.mp hx).1 y (msub.mp hy).1 ⟨e,st y hy x hx⟩
  have := (msub.mp hx).2.1.1
  have := (msub.mp hy).2.1.2
  omega

theorem levelBound (n : U.Nodup) (h : Labels U (keep F) m a b) (i : Nat) :
    (sub U (selected a b i)).length ≤ (level F a b i).length + (sub U (debit a b i)).length := by
  let X := sub U (selected a b i)
  let p := fun x => ¬∃ y, F.anc x y ∧ selected a b i y
  let R := fun x t => F.anc x t ∧ ∀ z, F.anc x z → F.anc z t → b z ≤ (i : Int)
  have pay (x) (hx : x ∈ sub X (fun x => ¬p x)) : ∃ t ∈ sub U (debit a b i), R x t := by
    have ex : ∃ y, F.anc x y ∧ selected a b i y := Classical.byContradiction (msub.mp hx).2
    have small := (msub.mp (msub.mp hx).1).2.1
    have step (y) (hy : F.anc x y) (hi : (i : Int) < a y) :
        ∃ z ∈ U, (F.anc x z ∧ (i : Int) < b z) ∧ F.anc z y := by
      have edge (u) (hu : F.anc u y) (e : D u y) : (i : Int) < b u := by
        have d := h.edge u (F.down hu).1 y (F.down hu).2.1 ⟨e,fun e' => by
          have := (F.down hu).2.2;have := (F.down e').2.2;omega⟩
        omega
      rcases F.parent hy with e|⟨z,hz,zy,e⟩
      · have := edge x hy e;omega
      · exact ⟨z,(F.down hz).2.1,⟨hz,edge z zy e⟩,zy⟩
    obtain ⟨y,hy,_,hi⟩ := ex
    obtain ⟨z,hz,hb,_⟩ := step _ hy hi
    obtain ⟨t,ht,⟨xt,it⟩,mx⟩ := top (p:=fun w => F.anc x w ∧ (i : Int) < b w) U F.fin ⟨_,hz,hb⟩
    have mid : ∀ z, F.anc x z → F.anc z t → b z ≤ (i : Int) := by
      intro z xz zt
      apply Int.le_of_not_gt;intro g
      have := mx z (F.down xz).2.1 ⟨xz,g⟩
      have := (F.down zt).2.2;omega
    have sm : a t ≤ (i : Int) := by
      apply Int.le_of_not_gt; intro g
      obtain ⟨w,_,⟨xw,iw⟩,wt⟩ := step t xt g
      have := mid _ xw wt;omega
    exact ⟨t,msub.mpr ⟨ht,sm,it⟩,xt,mid⟩
  have nx : X.Nodup := n.sublist (sublist ..)
  have le := injectBound (nx.sublist (sublist X (fun x => ¬p x))) R pay (by
    intro x hx y hy t ht rx ry
    have deeper (u v) (hu : R u t) (hv : R v t) (small : b u ≤ (i : Int)) (hi : (i : Int) < a v)
        (lt : F.fin v < F.fin u) : False := by
      have uv := fork F hu.1 hv.1 lt
      have E (w) (hw : F.anc w v) (e : D w v) : (i : Int) < b w := by
        have := h.edge w (F.down hw).1 v (F.down hw).2.1 ⟨e,fun ee => by
          have := (F.down hw).2.2;have := (F.down ee).2.2;omega⟩
        omega
      rcases F.parent uv with e|⟨z,uz,zv,e⟩
      · have := E u uv e
        omega
      · have := E z zv e;have := hu.2 z uz (F.trans zv hv.1);omega
    have px := (msub.mp (msub.mp hx).1).2
    have py := (msub.mp (msub.mp hy).1).2
    apply F.inj _ (F.down rx.1).1 _ (F.down ry.1).1
    have t1 := Nat.le_of_not_gt (deeper x y rx ry px.1 py.2)
    have t2 := Nat.le_of_not_gt (deeper y x ry rx py.1 px.2)
    omega)
  have e : sub X p = level F a b i := by simp [X,p,level,bottom,sub,filter_filter, Bool.and_comm]
  have := splitLen X p
  rw [e] at this
  change X.length ≤ _
  omega
end Linial

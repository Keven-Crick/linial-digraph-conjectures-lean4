module
prelude
public import LinialDigraph.Level
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
def rooted (U : List V) (D : Arc V) (S : V → Prop) := ∀ A : V → Prop,
  (∃ x ∈ U, A x) → ∃ x ∈ U, A x ∧ (S x ∨ ∃ y ∈ U, ¬A y ∧ D y x)
structure Built (U : List V) (D : Arc V) (S : V → Prop) extends Forest U D where
  bound : ∀ x ∈ U, fin x < U.length
  start : ∀ x ∈ U, S x ∨ ∃ y, anc y x ∧ D y x
variable {S : V → Prop}
set_option maxHeartbeats 1200000
theorem graft {r : V} (h : Built U D (D r)) (nr : r ∉ U) (hs : S r)
    (hl : loopless D) : ∃ t : Built (r::U) D S,
      t.anc = fun x y => (x = r ∧ y ∈ U) ∨ h.anc x y := by
  let f := fun x => if x = r then U.length else h.fin x
  let A := fun x y => (x = r ∧ y ∈ U) ∨ h.anc x y
  have lt (x) (hx : x ∈ U) : f x = h.fin x := ite_eq_right (by intro e;subst x;contradiction)
  have topf : f r = U.length := by simp [f]
  have b (x) (hx : x ∈ U) : f x < f r := by rw [lt x hx,topf];exact h.bound x hx
  have d (x y) (e : h.anc x y) := h.down e
  refine ⟨⟨⟨f,A,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl⟩
  · intro x hx y hy e
    rcases mem_cons.mp hx with rfl|hu <;> rcases mem_cons.mp hy with rfl|hv
    · rfl
    · have := b y hv;omega
    · have := b x hu;omega
    · rw [lt _ hu,lt _ hv] at e;exact h.inj _ hu _ hv e
  · intro x y e
    rcases e with ⟨rfl,hy⟩|a
    · exact ⟨by simp,by simp [hy],b y hy⟩
    obtain ⟨u,v,w⟩ := d _ _ a
    exact ⟨by simp [u],by simp [v],by rw [lt _ u,lt _ v];exact w⟩
  · intro x y z a g
    rcases g with ⟨rfl,_⟩|g
    · rcases a with ⟨_,e⟩|e
      · contradiction
      · exact (nr (d _ _ e).2.1).elim
    rcases a with ⟨rfl,_⟩|e
    · exact .inl ⟨rfl,(d _ _ g).2.1⟩
    · exact .inr (h.trans e g)
  · intro x y z a hz lo hi
    rcases mem_cons.mp hz with rfl|u
    · rcases a with ⟨rfl,_⟩|a
      · omega
      · have := b x (d _ _ a).1;omega
    rcases a with ⟨rfl,_⟩|a
    · exact .inl ⟨rfl,u⟩
    obtain ⟨e,v,_⟩ := d _ _ a
    rw [lt _ u,lt _ v] at lo;rw [lt _ u,lt _ e] at hi
    exact .inr (h.interval a u lo hi)
  · intro x y e
    rcases e with ⟨rfl,hy⟩|a
    · rcases h.start y hy with e|⟨z,zy,ey⟩
      · exact .inl e
      · exact .inr ⟨z,.inl ⟨rfl,(d _ _ zy).1⟩,.inr zy,ey⟩
    · rcases h.parent a with e|⟨z,xz,zy,ey⟩
      · exact .inl e
      · exact .inr ⟨z,.inr xz,.inr zy,ey⟩
  · intro x hx y hy e
    rcases mem_cons.mp hx with rfl|u <;> rcases mem_cons.mp hy with rfl|v
    · exact (hl _ e).elim
    · exact .inl (b y v)
    · exact .inr (.inl ⟨rfl,u⟩)
    · rw [lt _ v,lt _ u];exact (h.back _ u _ v e).imp_right Or.inr
  · intro x hx;rcases mem_cons.mp hx with rfl|u
    · simp [topf]
    · have := b x u;rw [topf] at this;simp;omega
  · intro x hx;rcases mem_cons.mp hx with rfl|u
    · exact .inl hs
    · rcases h.start _ u with e|⟨z,zy,ey⟩
      · exact .inr ⟨_,.inl ⟨rfl,u⟩,e⟩
      · exact .inr ⟨_,.inr zy,ey⟩
theorem combine {l t : List V} (a : Built l D S) (b : Built t D S)
    (p : (l++t).Perm U) (dis : ∀ x ∈ l, x ∉ t)
    (sep : ∀ x ∈ l, ∀ y ∈ t, ¬D x y) : ∃ z : Built U D S,
      z.anc = fun x y => a.anc x y ∨ b.anc x y := by
  let f := fun x => if x ∈ l then a.fin x else b.fin x + l.length
  have m (x) : x ∈ U ↔ x ∈ l ∨ x ∈ t := p.mem_iff.symm.trans mem_append
  have le : U.length = l.length + t.length := by simpa using p.symm.length_eq
  have af (x) (h : x ∈ l) : f x = a.fin x ∧ f x < l.length := by simp [f,h,a.bound _ h]
  have bf (x) (h : x ∈ t) : f x = b.fin x + l.length ∧ l.length ≤ f x := by
    have hh : x ∉ l := fun e => dis x e h
    simp [f,hh]
  have ad (x y) (h : a.anc x y) := a.down h
  have bd (x y) (h : b.anc x y) := b.down h
  refine ⟨⟨⟨f,fun x y => a.anc x y ∨ b.anc x y,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl⟩
  · intro x hx y hy e
    rcases (m _).mp hx with u|u <;> rcases (m _).mp hy with v|v
    · exact a.inj _ u _ v (by rw [←(af _ u).1,←(af _ v).1,e])
    · have := af _ u;have := bf _ v;omega
    · have := bf _ u;have := af _ v;omega
    · apply b.inj _ u _ v;have := bf _ u;have := bf _ v;omega
  · intro x y e
    rcases e with e|e
    · obtain ⟨u,v,w⟩ := ad _ _ e
      exact ⟨(m _).mpr (.inl u),(m _).mpr (.inl v),by have := af _ u;have := af _ v;omega⟩
    · obtain ⟨u,v,w⟩ := bd _ _ e
      exact ⟨(m _).mpr (.inr u),(m _).mpr (.inr v),by have := bf _ u;have := bf _ v;omega⟩
  · intro x y z e h
    rcases e with e|e <;> rcases h with h|h
    · exact .inl (a.trans e h)
    · exact (dis y (ad _ _ e).2.1 (bd _ _ h).1).elim
    · exact (dis y (ad _ _ h).1 (bd _ _ e).2.1).elim
    · exact .inr (b.trans e h)
  · intro x y z e hz lo hi
    rcases e with e|e
    · obtain ⟨u,v,_⟩ := ad _ _ e
      have := af _ u;have := af _ v
      rcases (m _).mp hz with w|w
      · have := af _ w;exact .inl (a.interval e w (by omega) (by omega))
      · have := bf _ w;omega
    · obtain ⟨u,v,_⟩ := bd _ _ e
      have := bf _ u;have := bf _ v
      rcases (m _).mp hz with w|w
      · have := af _ w;omega
      · have := bf _ w;exact .inr (b.interval e w (by omega) (by omega))
  · intro x y e
    rcases e with e|e
    · rcases a.parent e with e|⟨z,w,v,u⟩
      · exact .inl e
      · exact .inr ⟨z,.inl w,.inl v,u⟩
    · rcases b.parent e with e|⟨z,w,v,u⟩
      · exact .inl e
      · exact .inr ⟨z,.inr w,.inr v,u⟩
  · intro x hx y hy e
    rcases (m _).mp hx with u|u <;> rcases (m _).mp hy with v|v
    · rw [(af _ u).1,(af _ v).1];exact (a.back _ u _ v e).imp_right Or.inl
    · exact (sep x u y v e).elim
    · left;have := bf _ u;have := af _ v;omega
    · rw [(bf _ u).1,(bf _ v).1,Nat.add_lt_add_iff_right];exact (b.back _ u _ v e).imp_right Or.inr
  · intro x hx
    change f x < U.length
    rcases (m _).mp hx with h|h
    · have := af _ h;omega
    · have := bf _ h;have := b.bound _ h;omega
  · intro x hx
    rcases (m _).mp hx with h|h
    · rcases a.start _ h with q|⟨y,g,r⟩
      · exact .inl q
      · exact .inr ⟨_,.inl g,r⟩
    · rcases b.start _ h with q|⟨y,g,r⟩
      · exact .inl q
      · exact .inr ⟨_,.inr g,r⟩

theorem search (n : U.Nodup) (hl : loopless D) (h : rooted U D S) :
    Nonempty (Built U D S) := by
  induction U using lenInd generalizing S with
  | ind U ih =>
    by_cases e : U = []
    · subst U
      refine ⟨⟨⟨fun _ => 0, fun _ _ => False,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;> simp
    obtain ⟨v,hv⟩ := exists_mem_of_ne_nil U e
    obtain ⟨r,hr,_,sr⟩ := h (fun _ => True) ⟨v,hv,trivial⟩
    simp at sr
    let A := fun x => ∀ B : V → Prop, B r → (∀ y ∈ U, B y → ∀ z ∈ U, D y z → B z) → B x
    have ar : A r := fun _ br _ => br
    have cl (x) (hx : x ∈ U) (ax : A x) (y) (hy : y ∈ U) (e : D x y) : A y :=
      fun B br hc => hc x hx (ax B br hc) y hy e
    let t := sub U (fun x => ¬A x)
    have hh := split U A
    obtain ⟨l,lp⟩ := pull (msub.mpr ⟨hr,ar⟩ : r ∈ sub U A)
    have p : ((r::l)++t).Perm U := (lp.symm.append_right _).trans hh
    obtain ⟨nr,nt,dis⟩ := nodup_append.mp (p.symm.nodup n)
    have ml (x) : x ∈ r::l ↔ x ∈ U ∧ A x := lp.mem_iff.symm.trans msub
    have len := p.length_eq;simp only [length_append,length_cons] at len
    obtain ⟨a⟩ := ih l (by omega) (nodup_cons.mp nr).2 (S:=D r) (by
      intro P hp
      apply Classical.byContradiction;intro hn
      obtain ⟨x,hx,px⟩ := hp
      have aa := ((ml _).mp (mem_cons_of_mem _ hx)).2
      refine aa (fun y => A y ∧ (y ∈ l → ¬P y)) ⟨ar,fun h => ((nodup_cons.mp nr).1 h).elim⟩
        (fun y hy byy z hz ey => ⟨cl _ hy byy.1 _ hz ey,fun zl pz => hn ⟨z,zl,pz,?_⟩⟩) |>.2 hx px
      rcases mem_cons.mp ((ml _).mpr ⟨hy,byy.1⟩) with rfl|yl
      · exact .inl ey
      · exact .inr ⟨y,yl,byy.2 yl,ey⟩)
    obtain ⟨g,_⟩ := graft a (nodup_cons.mp nr).1 sr hl
    obtain ⟨b⟩ := ih t (by omega) nt (S:=S) (by
      intro P hp
      obtain ⟨x,hx,px⟩ := hp
      obtain ⟨z,_,⟨zt,pz⟩,q⟩ := h (fun y => y ∈ t ∧ P y) ⟨x,(msub.mp hx).1,hx,px⟩
      refine ⟨z,zt,pz,q.imp_right ?_⟩
      rintro ⟨y,hy,ne,ey⟩
      have yt : y ∈ t := msub.mpr ⟨hy,fun ay => (msub.mp zt).2 (cl _ hy ay _ (msub.mp zt).1 ey)⟩
      exact ⟨y,yt,fun py => ne ⟨yt,py⟩,ey⟩)
    obtain ⟨z,_⟩ := combine g b p (fun x hx ht => dis x hx x ht rfl) (by
      intro x hx y hy d
      obtain ⟨xu,xa⟩ := (ml _).mp hx
      exact (msub.mp hy).2 (cl x xu xa y (msub.mp hy).1 d))
    exact ⟨z⟩

theorem forestExists (n : U.Nodup) (hl : loopless D) : Nonempty (Forest U D) := by
  obtain ⟨b⟩ := search n hl (S:=fun _ => True) (by
    rintro P ⟨x,hx,px⟩; exact ⟨x,hx,px,.inl trivial⟩)
  exact ⟨b.toForest⟩


theorem treeKeep (F : Forest U D) {x y} (e : treeStep F.anc x y) : keep F x y := by
  rcases F.parent e.1 with a|⟨z,xz,zy,_⟩
  · refine ⟨a,fun h => ?_⟩
    exact (forestLoopAux _ (F.trans h e.1))
  · exact (e.2 ⟨z,xz,zy⟩).elim
where
  forestLoopAux : loopless F.anc := fun _ h => Nat.lt_irrefl _ (F.down h).2.2

theorem rootedWalk (n : U.Nodup) (hl : loopless D) (h : rooted U D S)
    (r : V) (q : List V) (rs : S r) (inside : r::q ⊆ U)
    (nd : (r::q).Nodup) (walk : path D (r::q)) :
    ∃ f : Built U D S, (∀ z, ¬ f.anc z r) ∧ path (treeStep f.anc) (r::q) := by
  induction U using lenInd generalizing S r q with
  | ind U ih =>
    have hr := inside (mem_cons_self ..)
    let A := fun x => ∀ B : V → Prop, B r → (∀ y ∈ U, B y → ∀ z ∈ U, D y z → B z) → B x
    have ar : A r := fun _ br _ => br
    have cl (x) (hx : x ∈ U) (ax : A x) (y) (hy : y ∈ U) (e : D x y) : A y :=
      fun B br hc => hc x hx (ax B br hc) y hy e
    let t := sub U (fun x => ¬A x)
    have hh := split U A
    obtain ⟨l,lp⟩ := pull (msub.mpr ⟨hr,ar⟩ : r ∈ sub U A)
    have p : ((r::l)++t).Perm U := (lp.symm.append_right _).trans hh
    obtain ⟨nr,nt,dis⟩ := nodup_append.mp (p.symm.nodup n)
    have ml (x) : x ∈ r::l ↔ x ∈ U ∧ A x := lp.mem_iff.symm.trans msub
    have len := p.length_eq;simp only [length_append,length_cons] at len
    have hlr : rooted l D (D r) := by
      intro P hp
      apply Classical.byContradiction;intro hn
      obtain ⟨x,hx,px⟩ := hp
      have aa := ((ml _).mp (mem_cons_of_mem _ hx)).2
      refine aa (fun y => A y ∧ (y ∈ l → ¬P y)) ⟨ar,fun h => ((nodup_cons.mp nr).1 h).elim⟩
        (fun y hy byy z hz ey => ⟨cl _ hy byy.1 _ hz ey,fun zl pz => hn ⟨z,zl,pz,?_⟩⟩) |>.2 hx px
      rcases mem_cons.mp ((ml _).mpr ⟨hy,byy.1⟩) with rfl|yl
      · exact .inl ey
      · exact .inr ⟨y,yl,byy.2 yl,ey⟩
    have tail : q ⊆ l := by
      have closed (x) (s : List V) (hx : A x) (g : path D (x::s))
          (i : x::s ⊆ U) : ∀ y ∈ s, A y := by
        induction s generalizing x with
        | nil => simp
        | cons z s ih =>
          have az := cl x (i (mem_cons_self ..)) hx z (i (by simp)) g.1
          intro y hy;rcases mem_cons.mp hy with rfl|ys
          · exact az
          · exact ih z az g.2 (fun _ e => i (mem_cons_of_mem _ e)) y ys
      intro x hx
      have := (ml x).mpr ⟨inside (mem_cons_of_mem _ hx),closed r q ar walk inside x hx⟩
      exact (mem_cons.mp this).resolve_left (by intro e;subst x;exact (nodup_cons.mp nd).1 hx)
    obtain ⟨a,root,walkA⟩ : ∃ a : Built l D (D r),
        (∀ y u, q = y::u → ∀ z, ¬a.anc z y) ∧ path (treeStep a.anc) q := by
      cases q with
      | nil =>
        obtain ⟨a⟩ := search (nodup_cons.mp nr).2 hl hlr
        exact ⟨a,by simp,trivial⟩
      | cons y u =>
        obtain ⟨a,first,tree⟩ := ih l (by omega) (nodup_cons.mp nr).2 hlr y u walk.1 tail
          (nodup_cons.mp nd).2 walk.2
        exact ⟨a,by rintro _ _ e;cases e;exact first,tree⟩
    obtain ⟨g,ega⟩ := graft a (nodup_cons.mp nr).1 rs hl
    obtain ⟨b⟩ := search nt hl (S:=S) (by
      intro P hp
      obtain ⟨x,hx,px⟩ := hp
      obtain ⟨z,_,⟨zt,pz⟩,q⟩ := h (fun y => y ∈ t ∧ P y) ⟨x,(msub.mp hx).1,hx,px⟩
      refine ⟨z,zt,pz,q.imp_right ?_⟩
      rintro ⟨y,hy,ne,ey⟩
      have yt : y ∈ t := msub.mpr ⟨hy,fun ay => (msub.mp zt).2 (cl _ hy ay _ (msub.mp zt).1 ey)⟩
      exact ⟨y,yt,fun py => ne ⟨yt,py⟩,ey⟩)
    obtain ⟨f,ef⟩ := combine g b p (fun x hx ht => dis x hx x ht rfl) (by
      intro x hx y hy d
      obtain ⟨xu,xa⟩ := (ml _).mp hx
      exact (msub.mp hy).2 (cl x xu xa y (msub.mp hy).1 d))

    have top : ∀ z, ¬f.anc z r := by
      intro z e;rw [ef,ega] at e
      rcases e with (e|e)|e
      · exact (nodup_cons.mp nr).1 e.2
      · exact (nodup_cons.mp nr).1 (a.down e).2.1
      · exact dis r (by simp) r (b.down e).2.1 rfl
    have below (x y) (ay : f.anc x y) (yl : y ∈ l) (nx : x ≠ r) : a.anc x y := by
      rw [ef,ega] at ay
      rcases ay with (e|e)|e
      · exact (nx e.1).elim
      · exact e
      · exact (dis y (mem_cons_of_mem _ yl) y (b.down e).2.1 rfl).elim
    have bn (x) (xl : x ∈ l) : x ≠ r := by intro e;subst x;exact (nodup_cons.mp nr).1 xl
    have lift (x y) (xy : treeStep a.anc x y) : treeStep f.anc x y := by
      obtain ⟨xl,yl,_⟩ := a.down xy.1
      refine ⟨by rw [ef,ega];exact .inl (.inr xy.1),?_⟩
      rintro ⟨z,xz,zy⟩
      have nz : z ≠ r := by intro e;subst z;exact top _ xz
      have az := below z y zy yl nz
      exact xy.2 ⟨z,below x z xz (a.down az).1 (bn _ xl),az⟩
    have liftPath {p : List V} (w : path (treeStep a.anc) p) : path (treeStep f.anc) p := by
      induction p with
      | nil => trivial
      | cons x p ih =>
        refine ⟨?_,ih w.2⟩
        cases p with
        | nil => trivial
        | cons y t => exact lift x y w.1
    refine ⟨f,top,?_,liftPath walkA⟩
    cases q with
    | nil => trivial
    | cons y u =>
      have yl := tail (mem_cons_self ..)
      refine ⟨by rw [ef,ega];exact .inl (.inl ⟨rfl,yl⟩),?_⟩
      rintro ⟨z,rz,zy⟩
      have nz : z ≠ r := by intro e;subst z;exact top _ rz
      exact root y u rfl z (below z y zy yl nz)
end Linial

module
prelude
public import LinialDigraph.Grid
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
variable {s k a b : Nat} {G : List V → Prop} {B : List (Plus V) → Prop}
def fuse : Fam Cell → Fam V → Fam (Plus V)
  | h::w,p::q => (outside h ++ inside p)::fuse w q
  | _,_ => []
theorem fuseFacts {W : Fam Cell} {Q : Fam V} (e : W.length = Q.length) :
    ((fuse W Q).map old = Q) ∧ ((fuse W Q).map ext = W) ∧
    (∀ z ∈ fuse W Q, ∃ w ∈ W, ∃ q ∈ Q, z = outside w ++ inside q) ∧
    (∀ q ∈ Q, ∃ w ∈ W, outside w ++ inside q ∈ fuse W Q) := by
  induction W generalizing Q with
  | nil => cases Q <;> simp [fuse] at *
  | cons w W ih =>
    cases Q with
    | nil => simp at e
    | cons p Q =>
      obtain ⟨a,b,c,d⟩ := ih (by simpa using e : W.length = Q.length)
      refine ⟨by simp [fuse,a],by simp [fuse,b],?_,?_⟩
      · intro z hz;rw [fuse] at hz
        rcases mem_cons.mp hz with rfl|t
        · exact ⟨w,by simp,p,by simp,rfl⟩
        obtain ⟨u,hu,x,hx,e⟩ := c _ t
        exact ⟨_,mem_cons_of_mem _ hu,_,mem_cons_of_mem _ hx,e⟩
      · intro q hq;rw [fuse];rcases mem_cons.mp hq with rfl|t
        · exact ⟨w,mem_cons_self ..,mem_cons_self ..⟩
        obtain ⟨u,hu,he⟩ := d _ t
        exact ⟨_,mem_cons_of_mem _ hu,mem_cons_of_mem _ he⟩
structure Blocks (s k a b : Nat) (W : Fam Cell) : Prop where
  num : W.length = a
  len : ∀ w ∈ W, w.length = b
  nd : W.flatten.Nodup
  incl : W.flatten ⊆ grid s k
structure Mix (s k a b : Nat) (G : List V → Prop) (B : List (Plus V) → Prop) (W : Fam Cell)
    : Prop extends Blocks s k a b W where
  proj : ∀ p, p.Nodup → ext p ⊆ grid s k → B p → G (old p) ∧ (ext p).length ≤ b
  add : ∀ w ∈ W, ∀ q, G q → B (outside w ++ inside q)
  area : s*k = b*a

theorem fusePack {Q : Fam V} {W : Fam Cell} (h : pack U G Q)
    (e : W.length = Q.length) (n : W.flatten.Nodup) (t : W.flatten ⊆ grid s k)
    (g : ∀ w ∈ W, ∀ q, G q → B (outside w ++ inside q)) :
    pack (board U s k) B (fuse W Q) := by
  obtain ⟨l,r,m,_⟩ := fuseFacts e
  refine ⟨splitN _ (by rw [oFlat,l];exact h.1) (by rw [eFlat,r];exact n),?_,?_⟩
  · rw [boardSub,oFlat,eFlat,l,r];exact ⟨h.2.1,t⟩
  · intro z hz;obtain ⟨w,hw,p,hp,rfl⟩ := m z hz
    exact g _ hw _ (h.2.2 _ hp)

theorem mixValue {W : Fam Cell} (z : Mix s k a b G B W)
    (big : U.length < (a+1)*(b+1)) : saving (board U s k) B b = cover U G a := by
  apply Nat.le_antisymm
  · obtain ⟨P,hp,h⟩ := (savSpec (board U s k) B b).1
    have part (p) (e : p ∈ P) := z.proj p (piece hp e).1 ((boardSub _).mp (piece hp e).2.1).2 (hp.2.2 p e)
    have oldp := project (G:=G) hp (fun _ e => (part _ e).1)
    have eq := mixedSize P
    have l : (P.map old).length = P.length := length_map _
    by_cases le : P.length ≤ a
    · have extle : (P.map ext).flatten.length ≤ b*P.length := by
        rw [←length_map (f:=ext) (as:=P)]
        exact massHi (by intro q hq;obtain ⟨p,he,rfl⟩ := mem_map.mp hq;exact (part _ he).2)
      have := packDual oldp (by omega : (P.map old).length ≤ a);omega
    · have u := trim big oldp (by omega)
      rw [l] at u
      have t := (extN hp.1).length_le_of_subset ((boardSub _).mp hp.2.1).2
      rw [eFlat,gridLen,z.area] at t
      omega
  · obtain ⟨Q,hq,lq,e⟩ := (covSpec U G a).1
    have le : Q.length ≤ W.length := by rw [z.num];exact lq
    let T := W.take Q.length
    have st : T.Sublist W := take_sublist ..
    have eq : T.length = Q.length := by simp [T,Nat.min_eq_left le]
    have q := fusePack hq eq (s:=s) (k:=k) (B:=B) (z.nd.sublist (flatSub st))
      (fun _ h => z.incl ((flatSub st).subset h)) (fun _ hw => z.add _ (st.subset hw))
    obtain ⟨u,v,_,_⟩ := fuseFacts (Q:=Q) eq
    have len : (fuse T Q).length = Q.length := by rw [←length_map (f:=old),u]
    have sum := mixedSize (fuse T Q)
    rw [u,v,equalMass (s:=b) (fun w hw => z.len _ (st.subset hw)),eq] at sum
    have t := packSave q b
    rw [len] at t;omega
structure Separate (s k a b : Nat) (G : List V → Prop) (B : List (Plus V) → Prop)
    (W : Fam Cell) : Prop extends Blocks s k a b W where
  pure : ∀ p, p.Nodup → ext p ⊆ grid s k → B p →
    (ext p = [] ∧ G (old p)) ∨ (old p = [] ∧ (ext p).length ≤ b)
  left : ∀ q, G q → B (inside q)
  right : ∀ w ∈ W, B (outside w)
def unionOf (P : Fam V) (W : Fam Cell) := P.map inside ++ W.map outside
theorem unionPack {P : Fam V} {W : Fam Cell} (hp : pack U G P)
    (nd : W.flatten.Nodup) (t : W.flatten ⊆ grid s k)
    (g : ∀ q, G q → B (inside q)) (b : ∀ w ∈ W, B (outside w)) :
    pack (board U s k) B (unionOf P W) := by
  have e : (unionOf P W).flatten = inside P.flatten ++ outside W.flatten := by
    simp [unionOf,inside,outside,map_flatten];rfl
  refine ⟨?_,?_,?_⟩
  · rw [e];apply splitN <;> simp [hp.1,nd]
  · rw [e,boardSub];simp [hp.2.1,t]
  · intro p h
    rcases mem_append.mp h with u|v
    · obtain ⟨q,hq,rfl⟩ := mem_map.mp u;exact g _ (hp.2.2 _ hq)
    · obtain ⟨w,hw,rfl⟩ := mem_map.mp v;exact b _ hw
theorem unionLen (P : Fam V) (W : Fam Cell) :
    (unionOf P W).flatten.length = P.flatten.length + W.flatten.length := by
  unfold unionOf inside outside
  rw [flatten_append,←map_flatten,←map_flatten,length_append,length_map,length_map]
theorem sepBound {W : Fam Cell} (z : Separate s k a b G B W)
    (j : Nat) : cover (board U s k) B j ≤ saving U G b + b*j := by
  obtain ⟨P,hp,lq,e⟩ := (covSpec (board U s k) B j).1
  let f := fun p : List (Plus V) => old p ≠ []
  let X := sub P f
  let Y := sub P (fun x => ¬ f x)
  have pp : (X++Y).Perm P := split ..
  have part (p) (h : p ∈ P) := z.pure p (piece hp h).1 ((boardSub _).mp (piece hp h).2.1).2 (hp.2.2 p h)
  have xa (p) (h : p ∈ X) : ext p = [] ∧ G (old p) :=
    (part _ (msub.mp h).1).resolve_right fun u => (msub.mp h).2 u.1
  have hl : pack (board U s k) B X := restrict hp (sublist ..)
  have le := packSave (project (G:=G) hl (fun p h => (xa p h).2)) b
  rw [length_map] at le
  have ex : (X.map ext).flatten.length ≤ 0* (X.map ext).length := massHi (by
    intro v hv;obtain ⟨w,hw,rfl⟩ := mem_map.mp hv;rw [(xa _ hw).1];simp)
  rw [Nat.zero_mul] at ex
  have yb : Y.flatten.length ≤ b*Y.length := massHi (by
    intro p h
    have no : old p = [] := Classical.byContradiction (msub.mp h).2
    have := sizes p
    rcases part p (msub.mp h).1 with ⟨u,_⟩|⟨_,l⟩
    · simp [no,u] at this; omega
    · simp [no] at this;omega)
  have t := Nat.mul_le_mul_left b lq
  rw [←pp.length_eq,length_append,Nat.left_distrib] at t
  have len := pp.flatten.length_eq
  rw [flatten_append,length_append] at len
  have := mixedSize X
  omega
theorem sepValue {W : Fam Cell} (z : Separate s k a b G B W)
    (big : U.length < (a+1)*(b+1)) : cover (board U s k) B a = saving U G b + b*a := by
  apply Nat.le_antisymm (sepBound z a)
  obtain ⟨Q,hq,lq,le⟩ := saveSmall big G
  let T := W.take (a-Q.length)
  have st : T.Sublist W := take_sublist ..
  have tl : T.length + Q.length = a := by simp [T,z.num];omega
  have h := unionPack (s:=s) (k:=k) (B:=B) hq (z.nd.sublist (flatSub st))
    (fun _ e => z.incl ((flatSub st).subset e)) z.left (fun _ hw => z.right _ (st.subset hw))
  have q := packDual h (show (unionOf Q T).length ≤ a by simp [unionOf];omega)
  rw [unionLen,equalMass (s:=b) (fun _ hw => z.len _ (st.subset hw))] at q
  have eq := congrArg (fun n => b*n) tl
  simp only [Nat.left_distrib] at eq
  omega
end Linial

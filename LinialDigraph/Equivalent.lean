module
prelude
public import LinialDigraph.Hit
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
variable {s k : Nat} {Q P : Fam V}
set_option maxHeartbeats 900000
theorem backOrth (n : U.Nodup) (l : loopless D) (hk : 0 < k) (hs : 0 < s) (o : opt U D k Q)
    {C} (hc : pack (board U s k) (stable (prefixD D)) C) (le : C.length ≤ s)
    (g : orth (fill (board U s k) (fuse (along s k) Q)) C s) :
    ∃ R, full U (stable D) R ∧ orth R Q k ∧
      (large 2 R).length ≤ s := by
  let W := along s k
  let T := fuse W Q
  let A := large 1 (C.map old)
  have nums : W.length = Q.length := (lanes s k).num.trans o.2.1.symm
  obtain ⟨a,_,_,each⟩ := fuseFacts nums
  have part : pack U (stable D) (C.map old) := project hc (by
    intro p h x hx y hy;exact hc.2.2 _ h (.inl x) (inOld.mp hx) (.inl y) (inOld.mp hy))
  have ap : pack U (stable D) A := restrict part (sublist ..)
  have sg := fun (x : V) (_ : x ∈ U) => stableOne l x
  have f := fillFull n sg ap (liveNe _)
  have coverU (x) (hx : x ∈ U) (no : x ∉ A.flatten) : x ∈ Q.flatten := by
    have e : x ∉ (C.map old).flatten := by rw [←live (C.map old)];exact no
    rw [←oFlat] at e
    by_cases h : Sum.inl x ∈ T.flatten
    · rw [← inOld,oFlat,a] at h;exact h
    have z : [Sum.inl x] ∈ fill (board U s k) T :=
      mem_append_right _ (mem_map.mpr ⟨_,msub.mpr ⟨mBoard.mpr hx,h⟩,rfl⟩)
    have hit : hits C [Sum.inl x] = 1 := by
      rw [g _ z];simp;omega
    exact (e (inOld.mpr (allOfHits hc.1 hit (mem_cons_self ..)))).elim
  refine ⟨_,f,?_,?_⟩
  · intro p hp
    rcases mem_append.mp hp with u|v
    · apply reaches o.1.1 o.2.1
      obtain ⟨q,hq,rfl⟩ := mem_map.mp (msub.mp u).1
      obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ (liveNe _ _ u)
      intro b hb
      obtain ⟨w,hw,hw'⟩ := each _ hb
      have meet := g _ (mem_append_left _ hw')
      have sz : s ≤ (outside w ++ inside b).length := by
        simp [outside,inside,(lanes s k).len _ hw]
      have bound : hits C (outside w ++ inside b) ≤ C.length := (sublist C _).length_le
      obtain ⟨z,hz,hzq⟩ := (hitsAll (x:=outside w ++ inside b) (P:=C)).mp (by omega) q hq
      rcases mem_append.mp hz with a|a
      · obtain ⟨c,_,rfl⟩ := mem_map.mp a
        exact (hc.2.2 _ hq _ hzq _ (inOld.mp hx) trivial).elim
      · obtain ⟨y,hy,rfl⟩ := mem_map.mp a
        exact ⟨y,inOld.mpr hzq,hy⟩
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp v
      exact singleOrth o.1.1 rfl (by simpa using coverU x (msub.mp hx).1 (msub.mp hx).2) hk
  · have e : large 2 (fill U A) = large 2 A := by
      simp [large,fill,sub,filter_append,filter_eq_nil_iff,singles];grind
    rw [e]
    have r : (large 2 A).length ≤ A.length := (sublist ..).length_le
    have t : A.length ≤ (C.map old).length := (sublist ..).length_le
    simp at t;omega

theorem restrictedImplies (B : Berge (fun _ _ p => p.length = 1)) : AHH := by
  intro V U D n l k hk Q optQ
  let s := U.length+1
  have big : U.length < (k+1)*(s+1) := by rw [Nat.succ_mul];unfold s;omega
  obtain ⟨f,e,h⟩ := extendOptimal n big optQ (by unfold s;omega)
  obtain ⟨C,hc,le,g⟩ := B _ _ _ (boardN n _ _) (prefixLoop l) s (by unfold s;omega) _ f e h
  obtain ⟨R,fr,gr,_⟩ := backOrth n l hk (s:=s) (by unfold s;omega) optQ hc le g
  exact ⟨R,fr,gr⟩
def twins (s : Nat) (L : Fam V) := unionOf L [lane s 0]
def X (V : Type) (s : Nat) : List (Plus V) := outside (lane s 0)
theorem twShape (s : Nat) (L : Fam V) : twins s L = L.map inside ++ [X V s] := rfl
theorem twOld (s : Nat) (L : Fam V) : old (twins s L).flatten = L.flatten := by
  unfold twins unionOf inside
  rw [flatten_append,←map_flatten]
  change old (inside L.flatten ++ [outside (lane s 0)].flatten) = _
  simp
theorem twExt (s : Nat) (L : Fam V) : ext (twins s L).flatten = lane s 0 := by
  unfold twins unionOf inside
  rw [flatten_append,←map_flatten]
  change ext (inside L.flatten ++ [outside (lane s 0)].flatten) = _
  simp
@[simp] theorem xLen (s : Nat) : (X V s).length = s := by simp [X,outside,lane]
theorem twOpt (h : full U (path D) P) (hs : 0 < s) (eq : norm s P = pi U D s) :
    opt (board U s 2) (joinD D) ((large s P).length+1) (twins s (large s P)) := by
  let L := large s P
  have lp : pack U (path D) L := restrict h.1 (sublist ..)
  have st : [lane s 0].Sublist (along s 2) := by
    change [lane s 0].Sublist [lane s 0,lane s 1]
    exact .cons_cons _ (.cons _ .slnil)
  have b := pathSeparate D s 2
  have t : pack (board U s 2) (path (joinD D)) (twins s L) :=
    unionPack lp (b.nd.sublist (flatSub st)) (fun _ he => b.incl ((flatSub st).subset he)) b.left
      (fun _ he => b.right _ (st.subset he))
  have ln : (twins s L).length = L.length+1 := by simp [twShape]
  refine ⟨t,ln,?_,Nat.le_antisymm (packDual t (Nat.le_of_eq ln)) ?_⟩
  · intro p hp
    rw [twShape] at hp
    rcases mem_append.mp hp with a|a
    · obtain ⟨q,hq,rfl⟩ := mem_map.mp a
      have := h.2.2 q (msub.mp hq).1
      simpa [inside] using this
    · rw [mem_singleton.mp a];intro e;have := xLen (V:=V) s;rw [e] at this;simp at this;omega
  · have g := costEq P s
    rw [h.2.1,eq] at g
    unfold pi at g
    have := (savSpec U (path D) s).2.1
    have r := sepBound (U:=U) b ((large s P).length+1)
    rw [Nat.mul_succ] at r
    unfold twins lam;rw [unionLen];simp only [flatten_cons,flatten_nil,append_nil,lane,length_map,length_range]
    omega

theorem forceTwins {L : Fam V} {C : Fam (Plus V)}
    (n : U.Nodup) (_hs : 0 < s)
    (o : opt (board U s 2) (joinD D) (L.length+1) (twins s L))
    (f : full (board U s 2) (stable (joinD D)) C)
    (g : orth C (twins s L) (L.length+1)) (c) (hc : c ∈ C) (h : meets (X V s) c) :
    ∀ p ∈ twins s L, meets c p := by
  obtain ⟨y,hy,yc⟩ := h
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
  have inv : Sum.inr (i,1) ∈ board U s 2 := by simpa using mem_range.mp hi
  obtain ⟨d,hd,yd⟩ := mem_flatten.mp (fullMem f (boardN n s 2) inv)
  have miss : Sum.inr (i,1) ∉ (twins s L).flatten := by
    rw [←inExt,twExt];simp [lane]
  have ref := forced o.1.1 o.2.1 (g _ hd) yd miss
  obtain ⟨u,ud,ux⟩ := ref (X V s) (by simp [twShape])
  obtain ⟨v,hv,rfl⟩ := mem_map.mp ux
  obtain ⟨j,_,rfl⟩ := mem_map.mp hv
  have eq : i = j := by
    have a : ¬i < j := f.1.2.2 _ hd _ yd _ ud
    have b : ¬j < i := f.1.2.2 _ hd _ ud _ yd
    omega
  subst j
  rw [uniq f.1.1 hc hd yc ud]
  exact ref

theorem ahhClique (A : AHH) : Berge (fun D _ p => clique D p) := by
  intro V U D n l s hs P h eq hyp
  let L := large s P
  let Q := twins s L
  have o := twOpt h hs eq
  obtain ⟨C,f,g⟩ := A _ _ _ (boardN n s 2) (joinLoop l) _ (Nat.succ_pos _) Q o
  let T := touch C (X V s)
  have t : pack (board U s 2) (stable (joinD D)) T := restrict f.1 (sublist ..)
  have c : pack U (stable D) (T.map old) := project t (by
    intro p hp x hx y hy;exact t.2.2 _ hp (.inl x) (inOld.mp hx) (.inl y) (inOld.mp hy))
  have le : T.length = s := by
    have nx : (X V s).Nodup := mapND (laneND _ _) _ (by simp)
    have subx : X V s ⊆ C.flatten := by
      intro x hx;apply fullMem f (boardN n _ _)
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
      simpa using mem_range.mp hi
    unfold T
    rw [touchLen,shortHits f.1.1 nx subx,xLen]
    intro d hd u hu v hv ud vd
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    have a : ¬i < j := f.1.2.2 _ hd _ ud _ vd
    have b : ¬j < i := f.1.2.2 _ hd _ vd _ ud
    have e : i = j := by omega
    subst j;rfl
  have len : (T.map old).length ≤ s := by simp [le]
  have longMeet (p) (hp : p ∈ L) (d) (hd : d ∈ T) : meets p (old d) := by
    have e := forceTwins n hs o f g d (msub.mp hd).1 (msub.mp hd).2
    obtain ⟨x,hx,xi⟩ := e (inside p) (mem_append_left _ (mem_map.mpr ⟨_,hp,rfl⟩))
    obtain ⟨v,hv,rfl⟩ := mem_map.mp xi
    exact ⟨v,hv,inOld.mpr hx⟩
  have enough (p) (hp : p ∈ P) (short : p.length < s) : p ⊆ (T.map old).flatten := by
    intro x hx
    have miss : Sum.inl x ∉ Q.flatten := by
      unfold Q;rw [←inOld,twOld]
      intro u;obtain ⟨q,hq,xq⟩ := mem_flatten.mp u
      obtain ⟨qP,b⟩ := msub.mp hq
      have e := uniq h.1.1 hp qP hx xq
      subst q;omega
    have xU := (piece h.1 hp).2.1 hx
    obtain ⟨d,hd,xd⟩ := mem_flatten.mp (fullMem f (boardN n _ _) (mBoard.mpr xU))
    obtain ⟨v,vd,vx⟩ := forced o.1.1 o.2.1 (g _ hd) xd miss (X V s) (by simp [twShape])
    rw [←oFlat,inOld]
    exact mem_flatten.mpr ⟨d,msub.mpr ⟨hd,v,vx,vd⟩,xd⟩
  refine ⟨_,c,len,?_⟩
  intro p hp
  by_cases small : p.length < s
  · rw [Nat.min_eq_right (Nat.le_of_lt small)]
    apply shortHits c.1 (piece h.1 hp).1 (enough _ hp small)
    intro d hd u hu v hv ud vd
    apply Classical.byContradiction;intro ne
    exact (hyp p hp small u hu v hv ne).elim (c.2.2 d hd u ud v vd) (c.2.2 d hd v vd u ud)
  · have hq : p ∈ L := msub.mpr ⟨hp,by omega⟩
    have all : ∀ d ∈ T.map old, meets p d := by
      intro d hd;obtain ⟨x,hx,rfl⟩ := mem_map.mp hd;exact longMeet _ hq x hx
    rw [hitsAll.mpr all,Nat.min_eq_left (by omega)]
    simp [le]

theorem singleClique {p : List V} (e : p.length = 1) : clique D p := by
  cases p with
  | nil => simp at e
  | cons x l => simp at e;subst l;simp [clique]
theorem twoClique {p : List V} (e : p.length < 3) (a : path D p) : clique D p := by
  cases p with
  | nil => simp [clique]
  | cons x l =>
    cases l with
    | nil => exact singleClique rfl
    | cons y t =>
      have z : t = [] := by apply length_eq_zero_iff.mp;simp at e;omega
      subst t
      have xy : D x y := (show follows D x [y] ∧ _ from a).1
      simp [clique];grind
theorem cliqueImplies (h : Berge (fun D _ p => clique D p)) :
    Berge (fun _ _ p => p.length = 1) := by
  intro V U D n l s hs P a b e
  exact h _ _ _ n l _ hs P a b (fun _ hp lt => singleClique (e _ hp lt))
end Linial

module
prelude
public import LinialDigraph.Equivalent
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
variable {s k j : Nat}
theorem transT (x y z : Cell) (e : tournamentCopies x y) (h : tournamentCopies y z) :
    tournamentCopies x z := ⟨e.1.trans h.1, Nat.lt_trans e.2 h.2⟩
theorem capacity (s k j : Nat) : lam (grid s k) tournamentCopies j ≤ s*j := by
  obtain ⟨P,hp,le,e⟩ := (covSpec (grid s k) (path tournamentCopies) j).1
  have h : P.flatten.length ≤ s*P.length := massHi (by
    intro p h;obtain ⟨_,u,g⟩ := piece hp h
    exact colBound _ u ((pathPair transT g).imp (fun h => h.2)))
  unfold lam;rw [←e];exact Nat.le_trans h (Nat.mul_le_mul_left _ le)
theorem laneOpt (hs : 0 < s) (le : j ≤ k) :
    opt (grid s k) tournamentCopies j (along s j) := by
  have t := lanes s j
  have subg : grid s j ⊆ grid s k := by rintro ⟨a,b⟩ h;simp at *;omega
  have h : pack (grid s k) (path tournamentCopies) (along s j) :=
    ⟨t.nd,fun _ e => subg (t.incl e),fun _ e => pathOfPair (laneOrder e)⟩
  refine ⟨h,t.num,?_,Nat.le_antisymm (packDual h (Nat.le_of_eq t.num)) ?_⟩
  · intro p hp e;have := t.len _ hp;rw [e] at this;simp at this;omega
  · rw [equalMass t.len,t.num];exact capacity _ _ _
theorem laneLam (hs : 0 < s) (le : j ≤ k) : lam (grid s k) tournamentCopies j = s*j := by
  rw [←(laneOpt hs le).2.2.2,equalMass (lanes s j).len,(lanes s j).num]
theorem attained (s k : Nat) :
    full (grid (s+1) (k+1)) (stable tournamentCopies) (across (s+1) (k+1)) ∧
    orth (across (s+1) (k+1)) (along (s+1) k) k := by
  have a := layers (s+1) (k+1)
  refine ⟨⟨⟨a.nd,a.incl,?_⟩,?_,?_⟩,?_⟩
  · intro p hp x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    obtain ⟨m,_,rfl⟩ := mem_map.mp hy
    exact Nat.lt_irrefl _ e.2
  · rw [equalMass a.len,a.num,gridLen,Nat.mul_comm]
  · intro p hp e;have := a.len p hp;rw [e] at this;simp at this
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    apply reaches (lanes _ _).nd (lanes _ _).num
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hq
    exact ⟨(i,j),mem_map.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)),rfl⟩,
      mem_map.mpr ⟨i,hi,rfl⟩⟩

theorem forceLarge {Q C : Fam Cell}
    (o : opt (grid (s+1) (k+1)) tournamentCopies k Q)
    (f : full (grid (s+1) (k+1)) (stable tournamentCopies) C) (e : orth C Q k) :
    s+1 ≤ (large (k+1) C).length := by
  have ex : ∃ j ∈ range (k+1), ∀ i, (i,j) ∉ Q.flatten := by
    apply Classical.byContradiction;intro no
    have cover (j) (h : j ∈ range (k+1)) : ∃ p ∈ Q, ∃ i, (i,j) ∈ p := by
      apply Classical.byContradiction;intro z
      refine no ⟨j,h,fun i hi => ?_⟩
      obtain ⟨p,hp,ha⟩ := mem_flatten.mp hi; exact z ⟨p,hp,i,ha⟩
    have b := injectBound nodup_range (fun j p => ∃ i, (i,j) ∈ p) cover (by
      rintro a _ b _ p hp ⟨i,hx⟩ ⟨j,hy⟩
      have t := pathPair transT (o.1.2.2 _ hp)
      have q : ∀ x ∈ p, ∀ y ∈ p, x.2 = y.2 := by
        clear hp hx hy
        induction p with
        | nil => simp
        | cons x p ih =>
          obtain ⟨a,b⟩ := pairwise_cons.mp t
          intro u hu v hv
          rcases mem_cons.mp hu with rfl|l <;> rcases mem_cons.mp hv with rfl|r
          · rfl
          · exact (a v r).1
          · exact (a u l).1.symm
          · exact ih b _ l _ r
      exact q _ hx _ hy)
    rw [length_range,o.2.1] at b;omega
  obtain ⟨j,hj,miss⟩ := ex
  have pay (i) (hi : i ∈ range (s+1)) : ∃ p ∈ large (k+1) C, (i,j) ∈ p := by
    have h := mGrid.mpr ⟨mem_range.mp hi,mem_range.mp hj⟩
    obtain ⟨p,hp,hx⟩ := mem_flatten.mp (fullMem f (gridN _ _) h)
    have ne : hits Q p ≠ p.length := fun t => miss i (allOfHits o.1.1 t hx)
    have := e _ hp
    exact ⟨p,msub.mpr ⟨hp,by omega⟩,hx⟩
  have z := injectBound nodup_range (fun i p => (i,j) ∈ p) pay (by
    intro a _ b _ p hp ha hb
    have t := f.1.2.2 p (msub.mp hp).1
    have ab : ¬a < b := fun h => t _ ha _ hb ⟨rfl,h⟩
    have ba : ¬b < a := fun h => t _ hb _ ha ⟨rfl,h⟩
    omega)
  simpa using z

theorem sharpPrefix (s k : Nat) :
    let U := grid (s+1) (k+1)
    pi (board U s k) (prefixD tournamentCopies) s + lam U tournamentCopies k <
      (board U s k).length := by
  let U := grid (s+1) (k+1)
  let B := board U s k
  let W := along s k
  let Q := along (s+1) k
  let R := fuse W Q
  let p := lane (s+1) k
  have a := pathMix tournamentCopies s k
  have o := laneOpt (Nat.succ_pos s) (Nat.le_succ k)
  have e : W.length = Q.length := a.num.trans o.2.1.symm
  have h : pack B (path (prefixD tournamentCopies)) R := fusePack o.1 e a.nd a.incl a.add
  have nd : p.Nodup := laneND _ _
  have su : p ⊆ U := by
    intro x hx;obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mGrid.mpr ⟨mem_range.mp hi,Nat.lt_succ_self _⟩
  have pp : path tournamentCopies p :=
    pathOfPair (laneOrder (s:=s+1) (k:=k+1) (mem_map.mpr ⟨k,mem_range.mpr (Nat.lt_succ_self _),rfl⟩))
  have t : pack B (path (prefixD tournamentCopies)) [inside p] :=
    onePack (mapND nd _ (by simp)) (by
      intro x hx;obtain ⟨y,hy,rfl⟩ := mem_map.mp hx;exact mBoard.mpr (su hy))
      (pathIn (fun _ _ he => he) pp)
  obtain ⟨u,v,_,_⟩ := fuseFacts e
  have ht := together h t (by
    intro x hx hz
    simp only [flatten_cons,flatten_nil,append_nil] at hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    have z := inOld.mpr hx
    unfold R at z;rw [oFlat,u] at z
    exact Nat.lt_irrefl k (mGrid.mp (show (i,k) ∈ grid (s+1) k from z)).2)
  have z := packSave ht s
  have le := (savSpec B (path (prefixD tournamentCopies)) s).2.1
  have r : R.length = k := by
    have q := congrArg length u;rw [length_map,o.2.1] at q;exact q
  have ml : R.flatten.length = lam U tournamentCopies k + s*k := by
    have q := mixedSize R
    unfold R at q
    rw [u,v,equalMass a.len,a.num,o.2.2.2] at q
    exact q.symm
  rw [appendMass,length_append,r,ml,show [inside p].flatten.length = s+1 by simp [p,inside,lane],
    length_cons,length_nil,Nat.mul_succ] at z
  change B.length - saving B (path (prefixD tournamentCopies)) s + lam U tournamentCopies k < B.length
  omega
end Linial

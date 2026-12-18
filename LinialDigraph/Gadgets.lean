module
prelude
public import LinialDigraph.Bridge
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
variable {s k : Nat}
def row (k i : Nat) := (range k).map fun j => (i,j)
def across (s k : Nat) := (range s).map (row k)
def along (s k : Nat) := (range k).map (lane s)
theorem lanes (s k : Nat) : Blocks s k k s (along s k) :=
  ⟨by simp [along],by simp [along,lane],gridN _ _,fun _ h => h⟩
theorem layers (s k : Nat) : Blocks s k s k (across s k) := by
  refine ⟨by simp [across],by simp [across,row],?_,?_⟩
  · apply pairwise_flatten.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_map.mp hp
      exact mapND nodup_range _ (by simp)
    · apply pairwise_map.mpr
      refine (nodup_range (n:=s)).imp ?_
      intro x y ne v hv w hw e
      simp [row] at hv hw;grind
  · rintro ⟨x,y⟩ h
    simp [across,row,mem_flatten] at h
    simp;grind

theorem colBound (p : List Cell) (e : p ⊆ grid s k)
    (incr : p.Pairwise (fun u v => u.1 < v.1)) : p.length ≤ s := by
  have n : (p.map Prod.fst).Nodup := pairwise_map.mpr (incr.imp (fun h => Nat.ne_of_lt h))
  have b := n.length_le_of_subset (show p.map Prod.fst ⊆ range s by
    intro i hi;obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (mGrid.mp (e h)).1)
  simpa using b
theorem rowBound (p : List Cell) (nd : p.Nodup) (e : p ⊆ grid s k)
    (st : ∀ x ∈ p, ∀ y ∈ p, x.2 = y.2 → ¬ x.1 < y.1) : p.length ≤ k := by
  have n := mapND nd Prod.snd (by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    have a : ¬x < y := st _ hx _ hy eq
    have b : ¬y < x := st _ hy _ hx eq.symm
    exact Prod.ext (by change x = y;omega) eq)
  have b := n.length_le_of_subset (show p.map Prod.snd ⊆ range k by
    intro i hi;obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (mGrid.mp (e h)).2)
  simpa using b

theorem pathPair {l : List V} {R : Arc V}
    (tr : ∀ x y z, R x y → R y z → R x z) (h : path R l) : l.Pairwise R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have p := ih (show follows R a l ∧ path R l from h).2
    apply pairwise_cons.mpr;refine ⟨?_,p⟩
    intro b hb;cases l with
    | nil => contradiction
    | cons x l =>
      have e : R a x := (show follows R a (x::l) ∧ _ from h).1
      rcases mem_cons.mp hb with rfl|hl
      · exact e
      · exact tr _ _ _ e ((pairwise_cons.mp p).1 _ hl)

theorem pathOfPair {l : List V} (h : l.Pairwise D) : path D l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨e,h⟩ := pairwise_cons.mp h
    refine ⟨?_,ih h⟩
    cases l with
    | nil => trivial
    | cons b l => exact e _ (mem_cons_self ..)
theorem pathIn {R : Arc (Plus V)} (same : ∀ x y, D x y → R (.inl x) (.inl y))
    {l : List V} (h : path D l) : path R (inside l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [path] at h
    refine ⟨?_,ih h.2⟩
    cases l with
    | nil => trivial
    | cons b l => exact same a b h.1

theorem laneOrder {w : List Cell} (h : w ∈ along s k) :
    w.Pairwise tournamentCopies := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  exact pairwise_map.mpr ((pairwise_lt_range (n:=s)).imp (fun u => ⟨rfl,u⟩))
theorem lanePrefix {w : List Cell} (h : w.Pairwise tournamentCopies) {q} (hq : path D q) :
    path (prefixD D) (outside w ++ inside q) := by
  induction w with
  | nil => exact pathIn (fun _ _ e => e) hq
  | cons x w ih =>
    obtain ⟨a,b⟩ := pairwise_cons.mp h
    refine ⟨?_,ih b⟩
    cases w with
    | nil => cases q <;> trivial
    | cons y w => exact a _ (mem_cons_self ..)

theorem oldPath {R : Arc (Plus V)}
    (r : ∀ x y, R (.inl x) (.inl y) → D x y)
    (no : ∀ x y, ¬R (.inl x) (.inr y))
    (up : ∀ x y, R (.inr x) (.inr y) → x.1 < y.1)
    {p : List (Plus V)} (h : path R p) :
    path D (old p) ∧ (ext p).Pairwise (fun u v => u.1 < v.1) ∧
    (∀ x t, p = .inl x::t → ext p = []) := by
  induction p with
  | nil => exact ⟨trivial,by simp [ext],by simp⟩
  | cons a p ih =>
    rw [path] at h
    obtain ⟨o,g,t⟩ := ih h.2
    cases a with
    | inl x =>
      have f : follows D x (old p) ∧ ext p = [] := by
        cases p with
        | nil => exact ⟨trivial,rfl⟩
        | cons y p =>
          cases y with
          | inl y => exact ⟨r x y h.1,t y p rfl⟩
          | inr y => exact (no x y h.1).elim
      exact ⟨⟨f.1,o⟩,g,fun _ _ _ => f.2⟩
    | inr x =>
      refine ⟨o,pairwise_cons.mpr ⟨?_,g⟩,by simp⟩
      change ∀ y ∈ ext p, x.1 < y.1
      intro y hy
      cases p with
      | nil => contradiction
      | cons z p =>
        cases z with
        | inl z => rw [t _ _ rfl] at hy;contradiction
        | inr z =>
          have e := up x z h.1
          rcases mem_cons.mp (show y ∈ z::ext p from hy) with rfl|a
          · exact e
          · exact Nat.lt_trans e ((pairwise_cons.mp g).1 y a)

theorem pathMix (D : Arc V) (s k) : Mix s k k s (path D) (path (prefixD D)) (along s k) := by
  refine ⟨lanes _ _,?_,fun _ h _ e => lanePrefix (laneOrder h) e,rfl⟩
  intro p _nd incl h
  obtain ⟨o,g,_⟩ := oldPath (D:=D) (fun _ _ e => e) (fun _ _ e => e) (fun _ _ e => e.2) h
  exact ⟨o,colBound _ incl g⟩

theorem pathSeparate (D : Arc V) (s k) :
    Separate s k k s (path D) (path (joinD D)) (along s k) := by
  refine ⟨lanes _ _,?_,fun _ h => pathIn (fun _ _ e => e) h,?_⟩
  · intro p _nd incl h
    obtain ⟨o,g,_⟩ := oldPath (D:=D) (fun _ _ e => e) (fun _ _ e => e) (fun _ _ e => e) h
    have ex : old p = [] ∨ ext p = [] := by
      clear incl g o _nd
      induction p with
      | nil => exact .inl rfl
      | cons a t ih =>
        rw [path] at h
        cases a with
        | inl x => exact .inr ((oldPath (D:=D) (R:=joinD D) (fun _ _ e => e)
            (fun _ _ e => e) (fun _ _ e => e) (p:=.inl x::t) h).2.2 _ _ rfl)
        | inr x =>
          left;change old t = []
          cases t with
          | nil => rfl
          | cons b l =>
            cases b with
            | inl y => exact False.elim h.1
            | inr y =>
              apply (ih h.2 (by simp)).resolve_right;intro e
              have a : y ∈ ext (Sum.inr y :: l) := inExt.mpr (by simp)
              rw [e] at a;contradiction
    exact ex.elim (fun e => .inr ⟨e,colBound _ incl g⟩) (fun e => .inl ⟨e,o⟩)
  · intro w h;apply pathOfPair;apply pairwise_map.mpr
    exact (laneOrder h).imp (fun h => h.2)

theorem stableMix (D : Arc V) (s k) :
    Mix s k s k (stable D) (stable (joinD D)) (across s k) := by
  refine ⟨layers _ _,?_,?_,Nat.mul_comm ..⟩
  · intro p n incl h
    exact ⟨fun x hx y hy => h (.inl x) (inOld.mp hx) (.inl y) (inOld.mp hy),
      rowBound _ (extN n) incl (fun x hx y hy _ => h (.inr x) (inExt.mp hx) (.inr y) (inExt.mp hy))⟩
  · intro w hw q hq
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    rintro (x|x) hx (y|y) hy
    · exact hq x (by simpa [inside,outside] using hx) y (by simpa [inside,outside] using hy)
    · simp [joinD]
    · simp [joinD]
    · simp [outside,inside,row] at hx hy
      simp [joinD];grind

theorem stableSeparate (D : Arc V) (s k) :
    Separate s k s k (stable D) (stable (prefixD D)) (across s k) := by
  refine ⟨layers _ _,?_,?_,?_⟩
  · intro p n incl h
    by_cases e : old p = []
    · exact .inr ⟨e,rowBound _ (extN n) incl (fun x hx y hy eq lt =>
        h (.inr x) (inExt.mp hx) (.inr y) (inExt.mp hy) ⟨eq,lt⟩)⟩
    · obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ e
      exact .inl ⟨eq_nil_iff_forall_not_mem.mpr fun c hc =>
        h (.inr c) (inExt.mp hc) (.inl x) (inOld.mp hx) trivial,
        fun u hu v hv => h (.inl u) (inOld.mp hu) (.inl v) (inOld.mp hv)⟩
  · intro q h x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact h u hu v hv
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp hw
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    obtain ⟨j,_,rfl⟩ := mem_map.mp hu
    obtain ⟨l,_,rfl⟩ := mem_map.mp hv
    simp [prefixD]

theorem gaps (D : Arc V) (big : U.length < (k+1)*(s+1)) :
    ((lam (board U s k) (joinD D) k : Int) - chi (board U s k) (joinD D) k =
     (alpha U D s : Int) - pi U D s) ∧
    ((alpha (board U s k) (prefixD D) s : Int) - pi (board U s k) (prefixD D) s =
     (lam U D k : Int) - chi U D k) := by
  have b := big;rw [Nat.mul_comm] at b
  unfold pi chi lam alpha
  rw [sepValue (pathSeparate D s k) big,mixValue (stableMix D s k) b,
      sepValue (stableSeparate D s k) b,mixValue (pathMix D s k) big,boardLen,Nat.mul_comm k s]
  have := (covSpec U (path D) k).2.1
  have := (savSpec U (path D) s).2.1
  have := (covSpec U (stable D) s).2.1
  have := (savSpec U (stable D) k).2.1
  omega
end Linial

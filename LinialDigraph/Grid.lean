module
prelude
public import LinialDigraph.Family
public import LinialDigraph.Core
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
abbrev Plus (V : Type) := V ⊕ Cell
def old (L : List (Plus V)) := L.filterMap (fun x => match x with
  | .inl v => some v | _ => none)
def ext (L : List (Plus V)) := L.filterMap (fun x => match x with
  | .inr v => some v | _ => none)
def inside (p : List V) : List (Plus V) := p.map Sum.inl
def outside (p : List Cell) : List (Plus V) := p.map Sum.inr
variable {x : V} {s k : Nat} {p : List (Plus V)} {c : Cell}
@[simp] theorem inOld : x ∈ old p ↔ Sum.inl x ∈ p := by
  induction p with
  | nil => simp [old]
  | cons a l ih => cases a <;> simp_all [old]
@[simp] theorem inExt : c ∈ ext p ↔ Sum.inr c ∈ p := by
  induction p with
  | nil => simp [ext]
  | cons a l ih => cases a <;> simp_all [ext]
theorem sizes (p : List (Plus V)) : (old p).length + (ext p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [old,ext] at * <;> omega
theorem oldN (n : p.Nodup) : (old p).Nodup := by
  induction p with
  | nil => simp [old]
  | cons a p ih =>
    obtain ⟨e,h⟩ := nodup_cons.mp n
    cases a with
    | inl x => exact nodup_cons.mpr ⟨fun t => e (inOld.mp t),ih h⟩
    | inr => exact ih h
theorem extN (n : p.Nodup) : (ext p).Nodup := by
  induction p with
  | nil => simp [ext]
  | cons a p ih =>
    obtain ⟨e,h⟩ := nodup_cons.mp n
    cases a with
    | inr x => exact nodup_cons.mpr ⟨fun t => e (inExt.mp t),ih h⟩
    | inl => exact ih h
theorem splitN (p : List (Plus V)) (a : (old p).Nodup) (b : (ext p).Nodup) : p.Nodup := by
  induction p with
  | nil => simp
  | cons x p ih =>
    cases x with
    | inl x =>
      obtain ⟨e,h⟩ := nodup_cons.mp (show (x::old p).Nodup from a)
      exact nodup_cons.mpr ⟨fun t => e (inOld.mpr t),ih h b⟩
    | inr x =>
      obtain ⟨e,h⟩ := nodup_cons.mp (show (x::ext p).Nodup from b)
      exact nodup_cons.mpr ⟨fun t => e (inExt.mpr t),ih a h⟩
@[simp] theorem oIn (p : List V) : old (inside p) = p := by induction p <;> simp_all [old,inside]
@[simp] theorem oOut (p : List Cell) : old (V:=V) (outside p) = [] := by induction p <;> simp_all [old,outside]
@[simp] theorem eIn (p : List V) : ext (inside p) = [] := by induction p <;> simp_all [ext,inside]
@[simp] theorem eOut (p : List Cell) : ext (V:=V) (outside p) = p := by induction p <;> simp_all [ext,outside]
@[simp] theorem oApp (p q : List (Plus V)) : old (p++q) = old p ++ old q := filterMap_append
@[simp] theorem eApp (p q : List (Plus V)) : ext (p++q) = ext p ++ ext q := filterMap_append
theorem oFlat (P : Fam (Plus V)) : old P.flatten = (P.map old).flatten := filterMap_flatten
theorem eFlat (P : Fam (Plus V)) : ext P.flatten = (P.map ext).flatten := filterMap_flatten
@[simp] theorem mGrid {i j : Nat} : (i,j) ∈ grid s k ↔ i < s ∧ j < k := by
  simp [grid,mem_flatten,lane];grind
@[simp] theorem mBoard : Sum.inl x ∈ board U s k ↔ x ∈ U := by simp [board]
@[simp] theorem gBoard : Sum.inr c ∈ board U s k ↔ c ∈ grid s k := by simp [board]
theorem boardSub (p : List (Plus V)) :
    p ⊆ board U s k ↔ old p ⊆ U ∧ ext p ⊆ grid s k := by
  refine ⟨fun h => ⟨fun _ hx => mBoard.mp (h (inOld.mp hx)),fun _ hx => gBoard.mp (h (inExt.mp hx))⟩,?_⟩
  rintro ⟨a,b⟩ (x|c) hx
  · exact mBoard.mpr (a (inOld.mpr hx))
  · exact gBoard.mpr (b (inExt.mpr hx))
theorem laneND (s j : Nat) : (lane s j).Nodup := mapND nodup_range _ (by simp)
theorem gridN (s k) : (grid s k).Nodup := by
  apply pairwise_flatten.mpr
  constructor
  · intro l hl;obtain ⟨j,_,rfl⟩ := mem_map.mp hl;exact laneND _ _
  · apply pairwise_map.mpr
    refine (nodup_range (n:=k)).imp ?_
    intro i j ne x hx y hy eq
    simp [lane] at hx hy;grind
theorem boardN (n : U.Nodup) (s k) : (board U s k).Nodup := by
  change (inside U ++ outside (grid s k)).Nodup
  apply splitN <;> simp [n,gridN]
theorem equalMass {P : Fam V} {s} (h : ∀ p ∈ P, p.length = s) : P.flatten.length = s*P.length :=
  Nat.le_antisymm (massHi fun _ hp => Nat.le_of_eq (h _ hp))
    (massLo fun _ hp => Nat.le_of_eq (h _ hp).symm)
@[simp] theorem gridLen (s k) : (grid s k).length = s*k := by
  unfold grid;rw [equalMass (s:=s) (by simp [lane])];simp
@[simp] theorem boardLen (U : List V) (s k) : (board U s k).length = U.length + s*k := by simp [board]
theorem project {G : List V → Prop} {B : List (Plus V) → Prop} {P}
    (h : pack (board U s k) B P) (g : ∀ p ∈ P, G (old p)) :
    pack U G (P.map old) := by
  refine ⟨?_,?_,by simpa using g⟩
  · rw [←oFlat];exact oldN h.1
  · rw [←oFlat];exact ((boardSub _).mp h.2.1).1
theorem mixedSize (P : Fam (Plus V)) :
    (P.map old).flatten.length + (P.map ext).flatten.length = P.flatten.length := by
  rw [←oFlat,←eFlat];apply sizes
end Linial

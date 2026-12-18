module
prelude
public import Init
@[expose] public section
noncomputable section
open Classical
namespace Linial
abbrev Arc (V : Type) := V → V → Prop
abbrev Fam (V : Type) := List (List V)
variable {V : Type}
def loopless (D : Arc V) := ∀ x, ¬D x x
def follows (D : Arc V) (x : V) : List V → Prop
  | [] => True
  | y::_ => D x y
def path (D : Arc V) : List V → Prop
  | [] => True
  | x::p => follows D x p ∧ path D p
def stable (D : Arc V) (p : List V) := ∀ x ∈ p, ∀ y ∈ p, ¬D x y
def pack (U : List V) (G : List V → Prop) (P : Fam V) :=
  P.flatten.Nodup ∧ P.flatten ⊆ U ∧ ∀ p ∈ P, G p
def full (U : List V) (G : List V → Prop) (P : Fam V) :=
  pack U G P ∧ P.flatten.length = U.length ∧ ∀ p ∈ P, p ≠ []
def norm (s : Nat) (P : Fam V) := (P.map (fun p => min s p.length)).sum
def maximum (A : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => if A (n+1) then n+1 else maximum A n
def cover (U : List V) (G : List V → Prop) (k : Nat) :=
  maximum (fun i => ∃ P, pack U G P ∧ P.length ≤ k ∧ P.flatten.length = i) U.length
def saving (U : List V) (G : List V → Prop) (s : Nat) :=
  maximum (fun i => ∃ P, pack U G P ∧ P.flatten.length - s*P.length = i) U.length
def lam (U : List V) (D : Arc V) := cover U (path D)
def alpha (U : List V) (D : Arc V) := cover U (stable D)
def pi (U : List V) (D : Arc V) (s : Nat) := U.length - saving U (path D) s
def chi (U : List V) (D : Arc V) (k : Nat) := U.length - saving U (stable D) k
structure Forest (U : List V) (D : Arc V) where
  fin : V → Nat
  anc : Arc V
  inj : ∀ x ∈ U, ∀ y ∈ U, fin x = fin y → x = y
  down : ∀ {x y}, anc x y → x ∈ U ∧ y ∈ U ∧ fin y < fin x
  trans : ∀ {x y z}, anc x y → anc y z → anc x z
  interval : ∀ {x y z}, anc x y → z ∈ U → fin y < fin z → fin z < fin x → anc x z
  parent : ∀ {x y}, anc x y → D x y ∨ ∃ z, anc x z ∧ anc z y ∧ D z y
  back : ∀ x ∈ U, ∀ y ∈ U, D x y → fin y < fin x ∨ anc y x
def keep {U : List V} {D : Arc V} (F : Forest U D) : Arc V := fun x y => D x y ∧ ¬ F.anc y x
def oriented (D : Arc V) := ∀ x y, D x y → ¬ D y x
def acyclic (D : Arc V) (u : List V) := ∀ S : List V, S ⊆ u → S ≠ [] →
  ∃ x ∈ S, ∀ y ∈ S, ¬D x y
def good {U : List V} {D : Arc V} (F : Forest U D) (P : Fam V) :=
  (∀ p ∈ P, stable D p ∧ stable F.anc p) ∧
  (oriented D → ∀ p ∈ P, ∀ q ∈ P, acyclic D (p ++ q))
def meets (x y : List V) := ∃ v ∈ x, v ∈ y
def hits (P : Fam V) (x : List V) := (P.filter fun p => decide (meets x p)).length
def orth (P C : Fam V) (s : Nat) := ∀ p ∈ P, hits C p = min s p.length
def clique (D : Arc V) (p : List V) := ∀ x ∈ p, ∀ y ∈ p, x ≠ y → D x y ∨ D y x
def opt (U : List V) (D : Arc V) (k : Nat) (Q : Fam V) :=
  pack U (path D) Q ∧ Q.length = k ∧ (∀ p ∈ Q, p ≠ []) ∧ Q.flatten.length = lam U D k
def AHH := ∀ (V : Type) (U : List V) (D : Arc V), U.Nodup → loopless D →
  ∀ k, 0 < k → ∀ Q, opt U D k Q → ∃ C, full U (stable D) C ∧ orth C Q k
def Berge (R : ∀ {V : Type}, Arc V → Nat → List V → Prop) :=
  ∀ (V : Type) (U : List V) (D : Arc V), U.Nodup → loopless D → ∀ s, 0 < s →
  ∀ P, full U (path D) P → norm s P = pi U D s → (∀ p ∈ P, p.length < s → R D s p) →
  ∃ C, pack U (stable D) C ∧ C.length ≤ s ∧ orth P C s
abbrev Cell := Nat × Nat
def lane (s j : Nat) := (List.range s).map fun i => (i,j)
def grid (s k : Nat) := ((List.range k).map (lane s)).flatten
def board (U : List V) (s k : Nat) : List (V ⊕ Cell) :=
  U.map Sum.inl ++ (grid s k).map Sum.inr
def joinD (D : Arc V) : Arc (V ⊕ Cell)
  | .inl x, .inl y => D x y
  | .inr x, .inr y => x.1 < y.1
  | _, _ => False
def prefixD (D : Arc V) : Arc (V ⊕ Cell)
  | .inl x, .inl y => D x y
  | .inr x, .inr y => x.2 = y.2 ∧ x.1 < y.1
  | .inr _, .inl _ => True
  | _, _ => False
def tournamentCopies : Arc Cell := fun x y => x.2 = y.2 ∧ x.1 < y.1
def unified {U : List V} {D : Arc V} (F : Forest U D) := acyclic (keep F) U ∧
  (∀ s, 0 < s → pi U D s ≤ pi U (keep F) s ∧ pi U (keep F) s ≤ alpha U D s ∧
    ∃ P, pack U (stable D) P ∧ P.length = s ∧ pi U (keep F) s ≤ P.flatten.length ∧ good F P) ∧
  (∀ k, 0 < k → chi U D k ≤ lam U (keep F) k ∧ lam U (keep F) k ≤ lam U D k ∧
    ∃ C, full U (stable D) C ∧ norm k C ≤ lam U (keep F) k ∧ good F C)
def treeStep (A : Arc V) : Arc V := fun x y => A x y ∧ ¬ ∃ z, A x z ∧ A z y
def cutPair (U : List V) (D : Arc V) (X T : List V) :=
  X.Nodup ∧ T.Nodup ∧ X ⊆ U ∧ T ⊆ U ∧ (∀ x ∈ X, x ∉ T) ∧
  ∀ x ∈ X, ∀ y ∈ X, ∀ p : List V, p ⊆ U → path D (x :: (p ++ [y])) → meets p T

end Linial

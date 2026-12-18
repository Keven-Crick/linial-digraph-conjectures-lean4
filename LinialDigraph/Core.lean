module
prelude
public import LinialDigraph.Colour
public import LinialDigraph.Norm
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
theorem stableOne (l : loopless D) (x) : stable D [x] := by simp [stable,l x]
theorem pathOne (D : Arc V) (x) : path D [x] := ⟨trivial,trivial⟩
theorem pathMono {E : Arc V} (h : ∀ x y, E x y → D x y) {p : List V} (g : path E p) :
    path D p := by
  induction p with
  | nil => trivial
  | cons x p ih =>
    rw [path] at *
    exact ⟨by cases p with
              | nil => trivial
              | cons y l => exact h x y g.1,ih g.2⟩
theorem weak {F : Forest U D} {P} (p : pack U (path (keep F)) P) : pack U (path D) P :=
  retype p fun _ _ => pathMono fun _ _ e => e.1
theorem keepLoop (l : loopless D) (F : Forest U D) : loopless (keep F) := fun x e => l x e.1
theorem forestLoop (F : Forest U D) : loopless F.anc :=
  fun _x h => Nat.lt_irrefl _ (F.down h).2.2
theorem pricePack (F : Forest U D) (n : U.Nodup) (l : loopless D) (s j : Nat) (hj : 0 < j) :
    ∃ (d : Nat) (P Q : Fam V), (U.length < j → d = 0) ∧
      pack U (fun p => stable D p ∧ stable F.anc p) P ∧ P.length = s+d ∧
      pack U (path (keep F)) Q ∧ Q.length ≤ j ∧
      U.length + s*Q.length + j*d ≤ P.flatten.length + Q.flatten.length := by
  obtain ⟨M,mo⟩ := optimum (legal (keep F)) (toll s) (slots U j)
    (by intro x;cases x with | none => trivial | some x => exact .inl rfl)
  obtain ⟨d,a,b,dz,h,eq⟩ := labelExists (keepLoop l F) hj mo
  obtain ⟨P,hp,lp,le⟩ := levels F n h
  obtain ⟨Q,hq,lq,cq⟩ := unpack s n mo.1 F.fin (keepLt F)
  refine ⟨d,P,Q,dz,hp,lp,hq,lq,?_⟩
  rw [← Int.ofNat_le,Int.natCast_add,Int.natCast_mul];omega

theorem unifiedProof (n : U.Nodup) (l : loopless D) (F : Forest U D) : unified F := by
  refine ⟨acyclicKeep F,?_,?_⟩
  · intro s _
    obtain ⟨d,P,Q,h,hp,lp,hq,_,le⟩ := pricePack F n l s (U.length+1) (by omega)
    have dz := h (by omega);subst d
    simp only [Nat.mul_zero,Nat.add_zero] at lp le
    have bs := packSave hq s
    have st : pack U (stable D) P := retype hp (fun _ _ e => e.1)
    have cap : P.flatten.length ≤ alpha U D s := packDual st (Nat.le_of_eq lp)
    have cov : pi U (keep F) s ≤ P.flatten.length := by unfold pi;omega
    refine ⟨?_,Nat.le_trans cov cap,_,st,lp,cov,makeGood hp⟩
    obtain ⟨R,hr,er⟩ := (savSpec U (path (keep F)) s).1
    have := packSave (weak hr) s;unfold pi;omega
  · intro k hk
    obtain ⟨d,P,Q,_,hp,lp,hq,lq,le⟩ := pricePack F n l 0 k hk
    simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero] at lp le
    have cov : Q.flatten.length ≤ lam U (keep F) k := packDual hq lq
    let B := fun p => stable D p ∧ stable F.anc p
    have g : ∀ x ∈ U, B [x] := fun x _ => ⟨stableOne l x,stableOne (forestLoop F) x⟩
    have pl : pack U B (large 1 P) := restrict hp (sublist ..)
    have t := fillFull n g pl (liveNe P)
    have tw := fillWeight n g pl (liveNe P) k
    rw [live] at tw
    have kl : k*(large 1 P).length ≤ k*P.length := Nat.mul_le_mul_left k (sublist ..).length_le
    have c : full U (stable D) (fill U (large 1 P)) := ⟨retype t.1 (fun _ _ e => e.1),t.2⟩
    have bound : norm k (fill U (large 1 P)) ≤ lam U (keep F) k := by rw [lp] at kl;omega
    refine ⟨Nat.le_trans (minNorm c) bound,?_,_,c,bound,makeGood t.1⟩
    obtain ⟨R,hr,lr,er⟩ := (covSpec U (path (keep F)) k).1
    exact Nat.le_trans (Nat.le_of_eq er.symm) (packDual (weak hr) lr)
theorem dualProof (n : U.Nodup) (l : loopless D) (k : Nat) (hk : 0 < k) :
    chi U D k ≤ lam U D k := by
  obtain ⟨F⟩ := forestExists n l
  have t := (unifiedProof n l F).2.2 k hk
  exact Nat.le_trans t.1 t.2.1
end Linial

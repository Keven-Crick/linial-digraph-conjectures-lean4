module
prelude
public import LinialDigraph.DFS
public import LinialDigraph.Count
@[expose] public section
noncomputable section
open Classical List
namespace Linial
variable {V : Type} {U : List V} {D : Arc V}
theorem acyclicKeep (F : Forest U D) : acyclic (keep F) U := by
  intro S h ne
  obtain ⟨x,hx,le⟩ := least (fun x => x ∈ S) F.fin (exists_mem_of_ne_nil _ ne)
  exact ⟨x,hx,fun y hy e => Nat.not_le.mpr (keepLt _ _ (h hx) _ (h hy) e) (le y hy)⟩

theorem twoClasses (F : Forest U D) (o : oriented D) (p q : List V)
    (sp : p ⊆ U) (sq : q ⊆ U) (hp : stable D p ∧ stable F.anc p)
    (hq : stable D q ∧ stable F.anc q) : acyclic D (p++q) := by
  intro S hs ne
  have su : S ⊆ U := by
    intro x hx;exact (mem_append.mp (hs hx)).elim (fun h => sp h) (fun h => sq h)
  apply Classical.byContradiction;intro no
  let bad := fun n => (∃ x ∈ S, F.fin x ≤ n) ∧
    ∀ x ∈ S, F.fin x ≤ n → ∃ y ∈ S, F.fin y ≤ n ∧ D x y
  have ex : ∃ n, bad n := by
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ ne
    obtain ⟨z,hz,_,mx⟩ := top (p:=fun _ => True) S F.fin ⟨x,hx,trivial⟩
    refine ⟨F.fin z,⟨z,hz,Nat.le_refl _⟩,fun u hu _ => ?_⟩
    apply Classical.byContradiction;intro h
    exact no ⟨u,hu,fun v hv e => h ⟨v,hv,mx _ hv trivial,e⟩⟩
  obtain ⟨n,⟨⟨v,hv,lv⟩,out⟩,mn⟩ := least bad id ex
  obtain ⟨x,hx,lx,mx⟩ := top (p:=fun x => F.fin x ≤ n) S F.fin ⟨_,hv,lv⟩
  have ant (z) (hz : z ∈ S) (lz : F.fin z ≤ n) (ne : z ≠ x) : F.anc x z := by
    have lt (w) (hw : w ∈ S) (lw : F.fin w ≤ n) (e : w ≠ x) : F.fin w < F.fin x :=
      Nat.lt_of_le_of_ne (mx w hw lw) (fun b => e (F.inj _ (su hw) _ (su hx) b))
    have l := lt _ hz lz ne
    apply Classical.byContradiction;intro na
    obtain ⟨y,hy,⟨ly,ny,ay⟩,mm⟩ := top (p:=fun t => F.fin t ≤ n ∧ t ≠ x ∧ ¬F.anc x t)
      S F.fin ⟨z,hz,lz,ne,na⟩
    have low := lt _ hy ly ny
    have h := mn (F.fin y) ⟨⟨y,hy,Nat.le_refl _⟩,by
      intro u hu lu
      obtain ⟨w,hw,lw,e⟩ := out u hu (by omega)
      by_cases le : F.fin w ≤ F.fin y
      · exact ⟨w,hw,le,e⟩
      · have wu : F.anc w u := (F.back _ (su hu) _ (su hw) e).resolve_left (by omega)
        by_cases eq : w = x
        · subst w
          by_cases eq' : u = y
          · subst u;contradiction
          · have neq : F.fin u ≠ F.fin y := fun h => eq' (F.inj _ (su hu) _ (su hy) h)
            exact (ay (F.interval wu (su hy) (by omega) low)).elim
        have ax : F.anc x w := Classical.byContradiction fun a => le (mm w hw ⟨lw,eq,a⟩)
        have xu := F.trans ax wu
        by_cases eq' : u = y
        · subst u;contradiction
        · have neq : F.fin u ≠ F.fin y := fun h => eq' (F.inj _ (su hu) _ (su hy) h)
          exact (ay (F.interval xu (su hy) (by omega) low)).elim⟩
    change n ≤ F.fin y at h;omega
  obtain ⟨y,hy,ly,xy⟩ := out x hx lx
  obtain ⟨z,hz,lz,yz⟩ := out y hy ly
  have a := ant y hy ly (by intro e;subst y;exact o _ _ xy xy)
  have b := ant z hz lz (by intro e;subst z;exact o _ _ xy yz)
  have X := mem_append.mp (hs hx)
  have Y := mem_append.mp (hs hy)
  have Z := mem_append.mp (hs hz)
  unfold stable at *
  grind

theorem makeGood {F : Forest U D} {P : Fam V}
    (h : pack U (fun p => stable D p ∧ stable F.anc p) P) : good F P :=
  ⟨h.2.2,fun o p hp q hq => twoClasses F o p q (piece h hp).2.1 (piece h hq).2.1
    (h.2.2 _ hp) (h.2.2 _ hq)⟩
end Linial

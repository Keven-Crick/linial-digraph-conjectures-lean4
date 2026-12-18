module
prelude
public import LinialDigraph.DAG
@[expose] public section
noncomputable section
open Classical
namespace Linial
variable {V : Type}
variable {U : List V} {D : Arc V}
theorem minimum_norm (n : U.Nodup) (G : List V → Prop) (one : ∀ x ∈ U, G [x]) (s : Nat) :
    (∃ P, full U G P ∧ norm s P = U.length - saving U G s) ∧
    (∀ Q, full U G Q → U.length - saving U G s ≤ norm s Q) :=
  ⟨realizes n one s,fun _ e => minNorm e⟩
theorem maximum_cover (U : List V) (G : List V → Prop) (k : Nat) :
    (∃ Q, pack U G Q ∧ Q.length ≤ k ∧ Q.flatten.length = cover U G k) ∧
    (∀ P, pack U G P → P.length ≤ k → P.flatten.length ≤ cover U G k) :=
  ⟨(covSpec U G k).1,(covSpec U G k).2.2⟩
theorem linial_dual (n : U.Nodup) (l : loopless D) (k : Nat) (hk : 0 < k) :
    chi U D k ≤ lam U D k :=
  dualProof n l k hk
theorem linial_unified (n : U.Nodup) (l : loopless D) :
    Nonempty (Forest U D) ∧ ∀ F : Forest U D, unified F :=
  ⟨forestExists n l,unifiedProof n l⟩
theorem orthogonal_equivalence :
    (AHH ↔ Berge (fun _ _ p => p.length = 1)) ∧
    (AHH ↔ Berge (fun D _ p => clique D p)) ∧ (Berge (fun _ _ _ => True) → AHH) :=
  ⟨⟨fun a => cliqueImplies (ahhClique a),restrictedImplies⟩,
   ⟨ahhClique,fun c => restrictedImplies (cliqueImplies c)⟩,
   fun h => restrictedImplies (by
     intro W u d n l s hs P f e _
     exact h W u d n l s hs P f e (by simp))⟩
theorem ahh_implies_berge_three (a : AHH) (n : U.Nodup) (l : loopless D)
    (P : Fam V) (h : full U (path D) P) (e : norm 3 P = pi U D 3) :
    ∃ C, pack U (stable D) C ∧ C.length ≤ 3 ∧ orth P C 3 :=
  ahhClique a V U D n l 3 (by decide) P h e (fun _ hp lt => twoClique lt (h.1.2.2 _ hp))
theorem gap_duality (U : List V) (D : Arc V) (s k : Nat) (big : U.length < (k+1)*(s+1)) :
    ((lam (board U s k) (joinD D) k : Int) - chi (board U s k) (joinD D) k =
     (alpha U D s : Int) - pi U D s) ∧
    ((alpha (board U s k) (prefixD D) s : Int) - pi (board U s k) (prefixD D) s =
     (lam U D k : Int) - chi U D k) :=
  gaps D big
theorem prefix_formula (U : List V) (D : Arc V) (s k : Nat) (big : U.length < (k+1)*(s+1)) :
    pi (board U s k) (prefixD D) s + lam U D k = (board U s k).length := by
  unfold pi lam
  rw [mixValue (pathMix D s k) big,boardLen]
  have := (covSpec U (path D) k).2.1;omega
theorem linial_primal (n : U.Nodup) (l : loopless D) (s : Nat) (hs : 0 < s) :
    pi U D s ≤ alpha U D s := by
  obtain ⟨F⟩ := forestExists n l
  have t := (unifiedProof n l F).2.1 s hs
  exact Nat.le_trans t.1 t.2.1
theorem orthogonal_threshold_sharp (k s : Nat) (_hk : 0 < k) (_hs : 0 < s) :
    let U := grid (s+1) (k+1)
    let D := tournamentCopies
    U.length = (k+1)*(s+1) ∧ opt U D k ((List.range k).map (lane (s+1))) ∧
    lam U D k + s < lam U D (k+1) ∧
    pi (board U s k) (prefixD D) s + lam U D k < (board U s k).length ∧
    (∃ C, full U (stable D) C ∧ orth C ((List.range k).map (lane (s+1))) k) ∧
    (∀ Q C, opt U D k Q → full U (stable D) C → orth C Q k →
      (C.filter fun p => @decide (k+1 ≤ p.length) (Classical.propDecidable _)).length ≥ s+1) := by
  dsimp only
  exact ⟨by simp [Nat.mul_comm],laneOpt (Nat.succ_pos _) (Nat.le_succ _),
    by rw [laneLam (Nat.succ_pos _) (Nat.le_succ _),laneLam (Nat.succ_pos _) (Nat.le_refl _),Nat.mul_succ];omega,
    sharpPrefix s k,⟨_,attained s k⟩,fun _ _ o f h => forceLarge o f h⟩
theorem floor_threshold_sharp (k : Nat) (hk : 0 < k) :
    let U := grid 3 (k+1)
    let D := tournamentCopies
    U.length / 3 = k+1 ∧ opt U D k ((List.range k).map (lane 3)) ∧
    ∀ Q C, opt U D k Q → full U (stable D) C → orth C Q k →
      3 ≤ (C.filter fun p => @decide (2 ≤ p.length) (Classical.propDecidable _)).length := by
  dsimp only
  refine ⟨by rw [gridLen];omega,laneOpt (by decide) (Nat.le_succ _),?_⟩
  intro Q C o f h
  have t : 3 ≤ (large (k+1) C).length := forceLarge (s:=2) o f h
  have mono (L : Fam Cell) : (large (k+1) L).length ≤ (large 2 L).length := by
    induction L with
    | nil => simp [large,sub]
    | cons p L ih =>
      by_cases e : k+1 ≤ p.length
      · have two : 2 ≤ p.length := by omega
        simp [large,sub,e,two] at *;omega
      · by_cases two : 2 ≤ p.length <;> simp [large,sub,e,two] at * <;> omega
  exact Nat.le_trans t (mono C)
theorem forest_through (n : U.Nodup) (l : loopless D) (p : List V) (nd : p.Nodup)
    (i : p ⊆ U) (h : path D p) :
    ∃ F : Forest U D, path (treeStep F.anc) p ∧ (∀ x y, treeStep F.anc x y → keep F x y) := by
  cases p with
  | nil =>
    obtain ⟨F⟩ := forestExists n l
    exact ⟨F,trivial,fun _ _ => treeKeep F⟩
  | cons x p =>
    obtain ⟨F,_,w⟩ := rootedWalk n l (S:=fun _ => True)
      (by rintro P ⟨y,hy,py⟩;exact ⟨y,hy,py,.inl trivial⟩) x p trivial i nd h
    exact ⟨F.toForest,w,fun _ _ => treeKeep _⟩
theorem dag_concavity (n : U.Nodup) (l : loopless D) (ac : acyclic D U) (j : Nat) :
    lam U D j ≤ lam U D (j+1) ∧ lam U D j + lam U D (j+2) ≤ 2 * lam U D (j+1) :=
  lambda_concavity n l ac j
theorem dag_conjugacy (n : U.Nodup) (l : loopless D) (ac : acyclic D U) (s : Nat) :
    U.length - pi U D s = ((List.range U.length).map fun j => lam U D (j+1) - lam U D j - s).sum :=
  conjugate_partitions n l ac s
theorem dag_stable_cuts (n : U.Nodup) (l : loopless D) (ac : acyclic D U) (s : Nat) :
    ∃ X T : Nat → List V, (∀ i < s, cutPair U D (X i) (T i)) ∧ (∀ i j, i ≠ j → ∀ x ∈ X i, x ∉ X j) ∧
      ((List.range s).map fun i => ((X i).length : Int) - (T i).length).sum = pi U D s :=
  stable_cut_exact n l ac s
end Linial

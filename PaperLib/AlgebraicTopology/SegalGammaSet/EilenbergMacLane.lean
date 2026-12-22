module

public import PaperLib.AlgebraicTopology.SegalGammaSet.Basic
public import Mathlib.Analysis.Normed.Ring.Int

import Mathlib.Basic.Sign.Basic

/-!
# Eilenberg--MacLane $\Gamma$-Sets, $\mathbb{S}$-Algebras, and Norm Submodules

Building on Segal's category $\Gamma^{\mathrm{op}}$, $\mathbb{S}$-modules, internal hom enrichment,
and $\mathbb{S}[\pm 1]$-modules, this module develops Segal's Eilenberg--MacLane functor $H$ on
additive commutative monoids and additive commutative groups together with its product, shift, and
full-faithfulness theorems. It then establishes $\mathbb{S}$-algebras (Segal $\Gamma$-rings) with
canonical examples $\mathbb{S}$, $\mathbb{S}[\pm 1]$, and $HR$, and defines the $\ell^1$-norm
sub-$\mathbb{S}[\pm 1]$-modules $\|HA\|_r \subseteq HA$ together with smash submultiplicativity.

## Main declarations

- `emMapFun`, `emSModule`, `emSpmModule`, `emMap`, `emSpmMap`, `emProdIso`, `emSpmProdIso`,
  `emHomEquiv`, `emSpmHomEquiv`, `emShiftIso`, `emInternalHomObjEquiv`,
  `SubSpmModule.ofAddSubgroup`: Eilenberg--MacLane functor $H$, products/shifts, and full
  faithfulness.
- `SAlgebra`, `SAlgebra.Hom`, `IsCommSAlgebra`, `sphereSAlgebra`, `spmSAlgebra`, `emSAlgebra`,
  `spmToEmSAlgebraHom`: $\mathbb{S}$-algebras, $\mathbb{S}$, $\mathbb{S}[\pm 1]$, $HR$, and
  $\mathbb{S}[\pm 1] \longrightarrow HR$.
- `IsNormBounded`, `normSubSpmModule`, `normSubSpmModule_mono`, `normSubSpmModule_isPartialSum_iff`,
  `normSubSpmModule_int_eq_floor`, `IsNormBounded.emSAlgebra_mul_div`, `normMulToInternalHom`,
  `normMulToInternalSpmHom`: $\ell^1$-norm submodules $\|HA\|_r$ and smash submultiplicativity.
-/

@[expose] public section

open CategoryTheory

section EilenbergMacLane

universe u

/-- Fiber-sum pushforward of $A$-valued tuples along $f : k_+ \longrightarrow \ell_+$ in
$\Gamma^{\mathrm{op}}$. -/
def emMapFun {A : Type u} [AddCommMonoid A] {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : Fin k → A) (j : Fin ℓ) : A :=
  ∑ i : Fin k, if f i.succ = j.succ then x i else 0

/-- Definitional unfolding of `emMapFun`. -/
lemma emMapFun_def {A : Type u} [AddCommMonoid A] {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : Fin k → A) (j : Fin ℓ) :
    emMapFun f x j = ∑ i : Fin k, if f i.succ = j.succ then x i else 0 := rfl

/-- Fiber-sum pushforward `emMapFun` sends the zero tuple to $0$. -/
@[simp, grind =] lemma emMapFun_zero {A : Type u} [AddCommMonoid A] {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) : emMapFun f (0 : Fin k → A) = 0 := by
  ext j; simp [emMapFun_def]

/-- Fiber-sum pushforward `emMapFun` distributes over pointwise tuple addition. -/
@[simp, grind =] lemma emMapFun_add {A : Type u} [AddCommMonoid A] {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x y : Fin k → A) :
    emMapFun f (x + y) = emMapFun f x + emMapFun f y := by
  ext j; simp [emMapFun_def, ← Finset.sum_add_distrib, ite_add_zero]

/-- Fiber-sum pushforward `emMapFun` along the identity morphism is the identity. -/
@[simp, grind =] lemma emMapFun_id {A : Type u} [AddCommMonoid A] (k : ℕ) (x : Fin k → A) :
    emMapFun (𝟙 (SegalGammaOp.mk k)) x = x := by ext j; simp [emMapFun_def, Fin.succ_inj]

private lemma emMapFun_of_equiv {A : Type u} [AddCommMonoid A] {k ℓ : ℕ}
    {f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ} (e : Fin k ≃ Fin ℓ)
    (hf : ∀ i : Fin k, f i.succ = (e i).succ) (x : Fin k → A) (j : Fin ℓ) :
    emMapFun f x j = x (e.symm j) := by
  simp only [emMapFun_def, hf, Fin.succ_inj]; rw [Finset.sum_eq_single (e.symm j)]
  · simp
  · intro i _ hi; simp [Ne.symm fun h : j = e i ↦ hi (e.symm_apply_eq.mpr h).symm]
  · exact fun hj ↦ absurd (Finset.mem_univ _) hj

/-- Functoriality of fiber-sum pushforward `emMapFun` under composition in
$\Gamma^{\mathrm{op}}$. -/
@[simp, grind =] lemma emMapFun_comp {A : Type u} [AddCommMonoid A] {k ℓ m : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (g : SegalGammaOp.mk ℓ ⟶ SegalGammaOp.mk m)
    (x : Fin k → A) : emMapFun (f ≫ g) x = emMapFun g (emMapFun f x) := by
  ext r; simp only [emMapFun_def, SegalGammaOp.comp_apply]
  have hsum : (∑ j : Fin ℓ, if g j.succ = r.succ then
        (∑ i : Fin k, if f i.succ = j.succ then x i else 0) else 0) =
      ∑ i : Fin k, ∑ j : Fin ℓ, if g j.succ = r.succ ∧ f i.succ = j.succ then x i else 0 := by
    rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hgj
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp [hgj]
    · exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hgj]).symm
  rw [hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Fin.eq_zero_or_eq_succ (f i.succ) with hfi | ⟨j₀, hfi⟩
  · simp [hfi, (Fin.succ_ne_zero _).symm]
  · simp only [hfi]; symm; refine Finset.sum_eq_single j₀ ?_ ?_ |>.trans (by simp)
    · intro j _ hj; simp [Fin.succ_inj, hj.symm]
    · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀

/-- Eilenberg--MacLane $\mathbb{S}$-module $HA$ associated to an additive commutative monoid $A$,
with level-$k$ carrier $\mathrm{Fin}\;k \to A$ pointed at $0$ and fiber-sum functoriality. -/
@[simps] def emSModule (A : Type u) [AddCommMonoid A] : SModule.{u} where
  obj k := Fin k → A; zero _ := 0; subsingleton_zero := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  map f x := emMapFun f x; map_zero f := emMapFun_zero f
  map_id := emMapFun_id; map_comp := emMapFun_comp

/-- Canonical equivalence between $\mathrm{Fin}\;k \to A$ and basepoint-vanishing $A$-valued
functions on $k_+$. -/
@[simps!] def emDivisorEquiv (A : Type u) [Zero A] (k : ℕ) :
    (Fin k → A) ≃ {φ : Fin (k + 1) → A // φ 0 = 0} where
  toFun x := ⟨Fin.cases 0 x, rfl⟩; invFun φ i := φ.val i.succ; left_inv _ := funext fun _ ↦ rfl
  right_inv φ := Subtype.ext (funext fun i ↦ by
    refine Fin.cases ?_ (fun _ ↦ rfl) i; exact φ.property.symm)

/-- Pointed evaluation equivalence $HA(1_+) \simeq A$ at the unique non-basepoint coordinate. -/
@[simps] def emObjOneEquiv (A : Type u) [AddCommMonoid A] : (emSModule A).obj 1 ≃ A where
  toFun x := x 0; invFun a _ := a
  left_inv x := funext fun i ↦ congrArg x (Subsingleton.elim 0 i); right_inv _ := rfl

/-- Fiber-sum pushforward `emMapFun` along `SegalGammaOp.coordProj` projects onto the $j$-th
coordinate. -/
@[simp, grind =] lemma emMapFun_coordProj {A : Type u} [AddCommMonoid A] (k : ℕ) (j : Fin k)
    (x : Fin k → A) : emMapFun (SegalGammaOp.coordProj k j) x = fun _ ↦ x j := by
  refine funext fun r ↦ ?_; rw [Subsingleton.elim r 0]
  change (∑ i : Fin k, if SegalGammaOp.coordProj k j i.succ = 1 then x i else 0) = x j
  rw [Finset.sum_eq_single j]; · simp
  · intro i _ hij; rw [SegalGammaOp.coordProj_succ_of_ne hij]; rfl
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Action of `SegalGammaOp.coordProj` on $HA$ projects onto the $j$-th coordinate. -/
@[grind =] lemma emSModule_map_coordProj {A : Type u} [AddCommMonoid A] (k : ℕ) (j : Fin k)
    (x : Fin k → A) : (emSModule A).map (SegalGammaOp.coordProj k j) x = fun _ ↦ x j :=
  emMapFun_coordProj k j x

/-- Fiber-sum pushforward `emMapFun` along `SegalGammaOp.foldMap` sums all coordinates. -/
@[simp, grind =] lemma emMapFun_foldMap {A : Type u} [AddCommMonoid A] (k : ℕ)
    (x : Fin k → A) : emMapFun (SegalGammaOp.foldMap k) x = fun _ ↦ ∑ i : Fin k, x i := by
  refine funext fun r ↦ ?_; rw [Subsingleton.elim r 0]
  change (∑ i : Fin k, if SegalGammaOp.foldMap k i.succ = 1 then x i else 0) = _; simp

/-- Action of `SegalGammaOp.foldMap` on $HA$ sums all coordinates. -/
@[grind =] lemma emSModule_map_foldMap {A : Type u} [AddCommMonoid A] (k : ℕ)
    (x : Fin k → A) : (emSModule A).map (SegalGammaOp.foldMap k) x = fun _ ↦ ∑ i : Fin k, x i :=
  emMapFun_foldMap k x

/-- Fiber-sum pushforward `emMapFun` along `SegalGammaOp.coordIncl` places $y(0)$ at coordinate
$j$ and $0$ elsewhere. -/
@[simp, grind =] lemma emMapFun_coordIncl {A : Type u} [AddCommMonoid A] (k : ℕ) (j : Fin k)
    (y : Fin 1 → A) (i : Fin k) :
    emMapFun (SegalGammaOp.coordIncl k j) y i = if j = i then y 0 else 0 := by
  change (∑ r : Fin 1, if SegalGammaOp.coordIncl k j r.succ = i.succ then y r else 0) = _
  rw [Finset.sum_eq_single 0]; · simp [SegalGammaOp.coordIncl_eq_elemMap, Fin.succ_inj]
  · intro r _ hr; exact absurd (Subsingleton.elim r 0) hr
  · intro h0; exact absurd (Finset.mem_univ (0 : Fin 1)) h0

/-- In $HA$, the partial sum relation holds if and only if $s$ equals the total sum of $x_j$. -/
theorem emSModule_isPartialSum_iff {A : Type u} [AddCommMonoid A] {k : ℕ}
    (x : Fin k → (emSModule A).obj 1) (s : (emSModule A).obj 1) :
    (emSModule A).IsPartialSum x s ↔ s 0 = ∑ j : Fin k, x j 0 := by
  rw [SModule.isPartialSum_iff]
  refine ⟨fun ⟨(z : Fin k → A), hz, hs⟩ ↦ ?_, fun hs ↦ ?_⟩
  · have hzj (j : Fin k) : z j = x j 0 :=
      (congrFun (emSModule_map_coordProj k j z) 0).symm.trans (congrFun (hz j) 0)
    have hfold := (congrFun (emSModule_map_foldMap k z) 0).symm.trans (congrFun hs 0)
    exact hfold.symm.trans (Finset.sum_congr rfl fun j _ ↦ hzj j)
  · exact ⟨fun j ↦ x j 0, fun j ↦ (emSModule_map_coordProj k j _).trans
      (funext fun r ↦ by rw [Subsingleton.elim r 0]),
      (emSModule_map_foldMap k _).trans (funext fun r ↦ by rw [Subsingleton.elim r 0, hs])⟩

/-- Eilenberg--MacLane $\mathbb{S}[\pm 1]$-module $HA$ associated to an additive commutative
group $A$, with pointwise additive inversion as the negation involution. -/
def emSpmModule (A : Type u) [AddCommGroup A] : SpmModule.{u} where
  toSModule := emSModule A
  neg := SModule.homMk (fun _ (x : Fin _ → A) i ↦ -(x i)) (fun _ ↦ funext fun _ ↦ neg_zero)
    (fun f x ↦ funext fun j ↦ by
      change -(∑ i : Fin _, if f i.succ = j.succ then x i else 0) =
        ∑ i : Fin _, if f i.succ = j.succ then -(x i) else 0
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp)
  neg_comp_neg := SModule.hom_ext fun _ x ↦ funext fun i ↦ neg_neg (x i)

/-- Underlying $\mathbb{S}$-module of `emSpmModule` is `emSModule`. -/
@[simp, grind =] lemma emSpmModule_toSModule (A : Type u) [AddCommGroup A] :
    (emSpmModule A).toSModule = emSModule A := rfl

/-- Levelwise negation on `emSpmModule` acts coordinatewise by additive inversion. -/
@[simp, grind =] lemma emSpmModule_neg_app {A : Type u} [AddCommGroup A] (k : ℕ)
    (x : (emSpmModule A).obj k) (i : Fin k) : (emSpmModule A).neg.app k x i = -(x i) := rfl

/-- Action of `SignType` on `emSpmModule` acts coordinatewise via `SignType.act`. -/
@[simp, grind =] lemma emSpmModule_smul_app {A : Type u} [AddCommGroup A] (c : SignType) (k : ℕ)
    (x : (emSpmModule A).obj k) (i : Fin k) :
    ((emSpmModule A).smul c).app k x i = c.act (x i) := by
  rcases c.trichotomy with rfl | rfl | rfl
  · simp
  · rw [SpmModule.smul_zero]; change (0 : A) = SignType.act 0 (x i); simp
  · rw [SpmModule.smul_one]; change x i = SignType.act 1 (x i); simp

/-- Functorial action $H\phi : HA \longrightarrow HB$ on Eilenberg--MacLane $\mathbb{S}$-modules. -/
@[simps! app] def emMap {A B : Type u} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) :
    emSModule A ⟶ emSModule B :=
  SModule.homMk (fun _ x i ↦ φ (x i)) (fun _ ↦ funext fun _ ↦ map_zero φ)
    (fun f x ↦ funext fun j ↦ by
      change φ (∑ i : Fin _, if f i.succ = j.succ then x i else 0) =
        ∑ i : Fin _, if f i.succ = j.succ then φ (x i) else 0
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp)

/-- `emMap` sends the identity additive monoid homomorphism to the identity on $HA$. -/
@[simp, grind =] lemma emMap_id (A : Type u) [AddCommMonoid A] :
    emMap (AddMonoidHom.id A) = 𝟙 (emSModule A) := SModule.hom_ext fun _ _ ↦ rfl

/-- `emMap` preserves composition of additive monoid homomorphisms. -/
@[simp, grind =] lemma emMap_comp {A B C : Type u} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] (φ : A →+ B) (ψ : B →+ C) : emMap (ψ.comp φ) = emMap φ ≫ emMap ψ :=
  SModule.hom_ext fun _ _ ↦ rfl

/-- Functorial action $H\phi : HA \longrightarrow HB$ on Eilenberg--MacLane
$\mathbb{S}[\pm 1]$-modules. -/
def emSpmMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) :
    emSpmModule A ⟶ emSpmModule B where
  toHom := emMap φ; map_neg' := SModule.hom_ext fun _ x ↦ funext fun i ↦ map_neg φ (x i)

/-- Underlying $\mathbb{S}$-module morphism of `emSpmMap` is `emMap`. -/
@[simp, grind =] lemma emSpmMap_toHom {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) : (emSpmMap φ).toHom = emMap φ := rfl

/-- `emSpmMap` sends the identity group homomorphism to the identity on $HA$. -/
@[simp, grind =] lemma emSpmMap_id (A : Type u) [AddCommGroup A] :
    emSpmMap (AddMonoidHom.id A) = 𝟙 (emSpmModule A) := SpmModule.Hom.ext (emMap_id A)

/-- `emSpmMap` preserves composition of additive group homomorphisms. -/
@[simp, grind =] lemma emSpmMap_comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (φ : A →+ B) (ψ : B →+ C) : emSpmMap (ψ.comp φ) = emSpmMap φ ≫ emSpmMap ψ :=
  SpmModule.Hom.ext (emMap_comp φ ψ)

/-- Sub-$\mathbb{S}[\pm 1]$-module $K^\bullet \subseteq HA$ of an additive subgroup $K \le A$. -/
def SubSpmModule.ofAddSubgroup {A : Type u} [AddCommGroup A] (K : AddSubgroup A) :
    SubSpmModule (emSpmModule A) where
  carrier k := {x : (emSpmModule A).obj k | ∀ i : Fin k, x i ∈ K}; zero_mem' _ _ := K.zero_mem
  map_mem' {_ _} f {x} hx j := by
    change (∑ i : Fin _, if f i.succ = j.succ then x i else 0) ∈ K
    refine K.sum_mem fun i _ ↦ by split_ifs; exacts [hx i, K.zero_mem]
  neg_mem' hx i := K.neg_mem (hx i)

/-- Membership criterion for `SubSpmModule.ofAddSubgroup` by coordinatewise membership in $K$. -/
@[simp, grind =] lemma SubSpmModule.mem_ofAddSubgroup_iff {A : Type u} [AddCommGroup A]
    (K : AddSubgroup A) {k : ℕ} {x : (emSpmModule A).obj k} :
    x ∈ (SubSpmModule.ofAddSubgroup K).carrier k ↔ ∀ i : Fin k, x i ∈ K := Iff.rfl

/-- The kernel of $H\phi$ coincides with `SubSpmModule.ofAddSubgroup` of `AddMonoidHom.ker`. -/
theorem ker_emSpmMap_eq {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) :
    SpmModule.Hom.ker (emSpmMap φ) = SubSpmModule.ofAddSubgroup φ.ker := by
  ext k x; exact (funext_iff : (fun i : Fin k ↦ φ (x i)) = (0 : Fin k → B) ↔ _)

/-- Canonical isomorphism $HK \cong$ `SubSpmModule.toSpmModule` of `SubSpmModule.ofAddSubgroup`
for $K \le A$. -/
def emSpmSubgroupIso {A : Type u} [AddCommGroup A] (K : AddSubgroup A) :
    emSpmModule K ≅ (SubSpmModule.ofAddSubgroup K).toSpmModule where
  hom := SpmModule.homMk (SModule.homMk
    (fun k (x : Fin k → K) ↦ (⟨fun i ↦ (x i).val, fun i ↦ (x i).property⟩ :
      (SubSpmModule.ofAddSubgroup K).toSpmModule.obj k)) (fun _ ↦ rfl)
    (fun f x ↦ Subtype.ext ((emMap K.subtype).naturality' f x))) (fun _ _ ↦ rfl)
  inv := SpmModule.homMk (SModule.homMk
    (fun k (x : (SubSpmModule.ofAddSubgroup K).toSpmModule.obj k) ↦
      (fun i : Fin k ↦ (⟨x.val i, x.property i⟩ : K) : (emSpmModule K).obj k)) (fun _ ↦ rfl)
    (fun f x ↦ funext fun j ↦ Subtype.ext
      (congrFun ((emMap K.subtype).naturality' f fun i ↦ ⟨x.val i, x.property i⟩).symm j)))
    (fun _ _ ↦ rfl)
  hom_inv_id := SpmModule.hom_ext fun _ _ ↦ rfl; inv_hom_id := SpmModule.hom_ext fun _ _ ↦ rfl

/-- Canonical product isomorphism $H(A \times B) \cong HA \times HB$ of $\mathbb{S}$-modules. -/
def emProdIso (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    emSModule (A × B) ≅ (emSModule A).prod (emSModule B) where
  hom := SModule.prodLift (emMap (AddMonoidHom.fst A B)) (emMap (AddMonoidHom.snd A B))
  inv := SModule.homMk (fun _ (p : (Fin _ → A) × (Fin _ → B)) i ↦ (p.1 i, p.2 i)) (fun _ ↦ rfl)
    (fun f p ↦ funext fun j ↦ Prod.ext
      (congrFun ((emMap (AddMonoidHom.fst A B)).naturality' f fun i ↦ (p.1 i, p.2 i)).symm j)
      (congrFun ((emMap (AddMonoidHom.snd A B)).naturality' f fun i ↦ (p.1 i, p.2 i)).symm j))
  hom_inv_id := SModule.hom_ext fun _ _ ↦ rfl; inv_hom_id := SModule.hom_ext fun _ _ ↦ rfl

/-- Canonical product isomorphism $H(A \times B) \cong HA \times HB$ of
$\mathbb{S}[\pm 1]$-modules. -/
def emSpmProdIso (A B : Type u) [AddCommGroup A] [AddCommGroup B] :
    emSpmModule (A × B) ≅ (emSpmModule A).prod (emSpmModule B) where
  hom := SpmModule.prodLift (emSpmMap (AddMonoidHom.fst A B)) (emSpmMap (AddMonoidHom.snd A B))
  inv := ⟨(emProdIso A B).inv, SModule.hom_ext fun _ _ ↦ rfl⟩
  hom_inv_id := SpmModule.Hom.ext (emProdIso A B).hom_inv_id
  inv_hom_id := SpmModule.Hom.ext (emProdIso A B).inv_hom_id

/-- Any $\mathbb{S}$-module morphism $HA \longrightarrow HB$ is determined coordinatewise by its
level-$1$ component. -/
lemma emHom_coord_eq {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (Φ : emSModule A ⟶ emSModule B) (k : ℕ) (x : Fin k → A) (j : Fin k) :
    Φ.app k x j = Φ.app 1 (fun _ ↦ x j) 0 := by
  have h1 := congrFun (SModule.naturality Φ (SegalGammaOp.coordProj k j) x) 0
  have hA : (emSModule A).map (SegalGammaOp.coordProj k j) x = fun _ ↦ x j :=
    emSModule_map_coordProj k j x
  have hB : (emSModule B).map (SegalGammaOp.coordProj k j) (Φ.app k x) = fun _ ↦ Φ.app k x j :=
    emSModule_map_coordProj k j (Φ.app k x)
  rw [hA, hB] at h1; exact h1.symm

private lemma sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ i : Fin 2, f i) = f 0 + f 1 := by
  rw [(by decide : (Finset.univ : Finset (Fin 2)) = {0, 1}), Finset.sum_pair (by decide)]

/-- Full and faithful embedding bijection $\mathrm{Hom}_{\mathbb{S}}(HA, HB) \simeq (A \to+ B)$. -/
def emHomEquiv (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    (emSModule A ⟶ emSModule B) ≃ (A →+ B) :=
  ⟨fun Φ ↦
    { toFun := fun a ↦ Φ.app 1 (fun _ ↦ a) 0
      map_zero' := congrFun (SModule.app_zero Φ 1) 0
      map_add' := fun a₁ a₂ ↦ by
        let z : (emSModule A).obj 2 := Fin.cases a₁ (fun _ ↦ a₂)
        let w : Fin 2 → B := Φ.app 2 z
        have hsum_z : (∑ i : Fin 2, z i) = a₁ + a₂ := (sum_fin_two z).trans rfl
        have hfold := congrFun (SModule.naturality Φ (SegalGammaOp.foldMap 2) z) 0
        have hA := emSModule_map_foldMap 2 (z : Fin 2 → A)
        have hB := emSModule_map_foldMap 2 w
        change Φ.app 1 ((emSModule A).map (SegalGammaOp.foldMap 2) (z : Fin 2 → A)) 0 =
          (emSModule B).map (SegalGammaOp.foldMap 2) w 0 at hfold
        rw [hA, hB, hsum_z] at hfold
        exact (hfold.trans (sum_fin_two w)).trans
          (congrArg₂ (· + ·) (emHom_coord_eq Φ 2 z 0) (emHom_coord_eq Φ 2 z 1)) },
   emMap, fun Φ ↦ SModule.hom_ext fun k x ↦ funext fun j ↦ (emHom_coord_eq Φ k x j).symm,
   fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl⟩

/-- Forward evaluation of `emHomEquiv` at an element $a \in A$. -/
@[simp, grind =] lemma emHomEquiv_apply {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (Φ : emSModule A ⟶ emSModule B) (a : A) : emHomEquiv A B Φ a = Φ.app 1 (fun _ ↦ a) 0 := rfl

/-- The inverse of `emHomEquiv` is `emMap`. -/
@[simp, grind =] lemma emHomEquiv_symm_apply {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) : (emHomEquiv A B).symm φ = emMap φ := rfl

/-- Full and faithful embedding bijection $\mathrm{Hom}_{\mathbb{S}[\pm 1]}(HA, HB) \simeq
(A \to+ B)$. -/
def emSpmHomEquiv (A B : Type u) [AddCommGroup A] [AddCommGroup B] :
    (emSpmModule A ⟶ emSpmModule B) ≃ (A →+ B) :=
  ⟨fun Φ ↦ emHomEquiv A B Φ.toHom, emSpmMap,
   fun Φ ↦ SpmModule.Hom.ext ((emHomEquiv A B).left_inv Φ.toHom),
   fun φ ↦ (emHomEquiv A B).right_inv φ⟩

/-- Forward evaluation of `emSpmHomEquiv` factors through `emHomEquiv`. -/
@[simp, grind =] lemma emSpmHomEquiv_apply {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (Φ : emSpmModule A ⟶ emSpmModule B) : emSpmHomEquiv A B Φ = emHomEquiv A B Φ.toHom := rfl

/-- The inverse of `emSpmHomEquiv` is `emSpmMap`. -/
@[simp, grind =] lemma emSpmHomEquiv_symm_apply {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) : (emSpmHomEquiv A B).symm φ = emSpmMap φ := rfl

private lemma smashMap_id_eq_smashPair_iff {k ℓ m : ℕ}
    (g : SegalGammaOp.mk ℓ ⟶ SegalGammaOp.mk m) (i' i : Fin k) (j : Fin ℓ) (r : Fin m) :
    SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g (SegalGammaOp.smashPair i' j) =
      SegalGammaOp.smashPair i r ↔ i' = i ∧ g j.succ = r.succ := by
  rcases Fin.eq_zero_or_eq_succ (g j.succ) with hgj | ⟨r', hgj⟩
  · simp [SegalGammaOp.smashMap_smashPair_of_right_zero (𝟙 (SegalGammaOp.mk k)) g i' hgj, hgj,
      (Fin.succ_ne_zero _).symm, (SegalGammaOp.smashPair_ne_zero _ _).symm]
  · simp [@SegalGammaOp.smashMap_smashPair_of_succ_succ _ _ _ _
      (𝟙 (SegalGammaOp.mk k)) g i' j i' r' rfl hgj, hgj, Fin.succ_inj]

private lemma emShift_sum_eq {B : Type u} [AddCommMonoid B] {k ℓ m : ℕ}
    (g : SegalGammaOp.mk ℓ ⟶ SegalGammaOp.mk m) (z : Fin (k * ℓ) → B) (i : Fin k) (r : Fin m) :
    (∑ p : Fin (k * ℓ), if SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g p.succ =
          (finProdFinEquiv (i, r)).succ then z p else 0) =
      ∑ j : Fin ℓ, if g j.succ = r.succ then z (finProdFinEquiv (i, j)) else 0 := by
  rw [← finProdFinEquiv.sum_comp]; simp only [Fintype.sum_prod_type]; rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g (SegalGammaOp.smashPair i j) =
        SegalGammaOp.smashPair i r then _ else 0) = _
    simp [smashMap_id_eq_smashPair_iff]
  · intro i' _ hii'; refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (if SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g (SegalGammaOp.smashPair i' j) =
        SegalGammaOp.smashPair i r then _ else 0) = 0
    simp [smashMap_id_eq_smashPair_iff, hii']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Canonical isomorphism $(HB)(k_+ \wedge -) \cong H(B^k)$. -/
def emShiftIso (B : Type u) [AddCommMonoid B] (k : ℕ) :
    (emSModule B).shift k ≅ emSModule (Fin k → B) where
  hom := SModule.homMk (fun _ (z : Fin _ → B) j i ↦ z (finProdFinEquiv (i, j))) (fun _ ↦ rfl)
    (fun {ℓ m} g (z : Fin (k * ℓ) → B) ↦ funext fun r ↦ funext fun i ↦ by
      change (∑ p : Fin (k * ℓ), if SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g p.succ =
            (finProdFinEquiv (i, r)).succ then z p else 0) =
        (∑ j : Fin ℓ, if g j.succ = r.succ then (fun i' ↦ z (finProdFinEquiv (i', j))) else 0) i
      rw [Finset.sum_apply, emShift_sum_eq g z i r]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> rfl)
  inv := SModule.homMk
    (fun _ (w : Fin _ → Fin k → B) p ↦ w (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1)
    (fun _ ↦ rfl)
    (fun {ℓ m} g (w : Fin ℓ → Fin k → B) ↦ funext fun p ↦ by
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective p
      let z : Fin (k * ℓ) → B := fun q ↦ w (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1
      change (∑ j : Fin ℓ,
          if g j.succ = (finProdFinEquiv.symm (finProdFinEquiv (i, r))).2.succ then w j else 0)
        (finProdFinEquiv.symm (finProdFinEquiv (i, r))).1 =
        ∑ q : Fin (k * ℓ), if SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g q.succ =
            (finProdFinEquiv (i, r)).succ then z q else 0
      rw [Equiv.symm_apply_apply, Finset.sum_apply, emShift_sum_eq g z i r]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs; · (dsimp only [z]; rw [Equiv.symm_apply_apply])
      · rfl)
  hom_inv_id := SModule.hom_ext fun _ (z : Fin _ → B) ↦ funext fun p ↦ by
    change z (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)) = z p
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  inv_hom_id := SModule.hom_ext fun _ (w : Fin _ → Fin k → B) ↦ funext fun j ↦ funext fun i ↦ by
    change w (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = w j i
    rw [Equiv.symm_apply_apply]

/-- Level-$k$ identification $\underline{\mathrm{Hom}}_{\mathbb{S}}(HA, HB)(k_+) \simeq
(\mathrm{Fin}\;k \to (A \to+ B))$. -/
def emInternalHomObjEquiv (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] (k : ℕ) :
    ((emSModule A).internalHom (emSModule B)).obj k ≃ (Fin k → (A →+ B)) :=
  Equiv.trans
    ⟨fun φ ↦ φ ≫ (emShiftIso B k).hom, fun ψ ↦ ψ ≫ (emShiftIso B k).inv,
     fun (φ : emSModule A ⟶ (emSModule B).shift k) ↦ by
       dsimp only; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id],
     fun ψ ↦ by dsimp only; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
    ((emHomEquiv A (Fin k → B)).trans
      { toFun := fun φ i ↦ (Pi.evalAddMonoidHom (fun _ : Fin k ↦ B) i).comp φ
        invFun := fun ψ ↦ { toFun := fun a i ↦ ψ i a, map_zero' := funext fun i ↦ map_zero (ψ i),
                            map_add' := fun a₁ a₂ ↦ funext fun i ↦ map_add (ψ i) a₁ a₂ }
        left_inv := fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
        right_inv := fun _ ↦ funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl })

end EilenbergMacLane

section SAlgebras

universe u

/-- An $\mathbb{S}$-algebra (Segal $\Gamma$-ring): an $\mathbb{S}$-module $A$ equipped with a
unit element $1 \in A(1_+)$ and associative, unital, natural smash-product multiplication. -/
structure SAlgebra : Type (u + 1) extends SModule.{u} where
  /-- Unit element $1 \in A(1_+)$. -/
  one : obj 1
  /-- Smash multiplication $A(k_+) \times A(\ell_+) \to A((k \cdot \ell)_+)$. -/
  mul : ∀ {k ℓ : ℕ}, obj k → obj ℓ → obj (k * ℓ)
  /-- Left basepoint absorption $* \cdot y = *$. -/
  mul_zero_left : ∀ {k ℓ : ℕ} (y : obj ℓ), mul (zero k) y = zero (k * ℓ)
  /-- Right basepoint absorption $x \cdot * = *$. -/
  mul_zero_right : ∀ {k ℓ : ℕ} (x : obj k), mul x (zero ℓ) = zero (k * ℓ)
  /-- Bifunctorial naturality of multiplication with respect to `SegalGammaOp.smashMap`. -/
  mul_naturality : ∀ {k₁ k₂ ℓ₁ ℓ₂ : ℕ} (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂)
    (g : SegalGammaOp.mk ℓ₁ ⟶ SegalGammaOp.mk ℓ₂) (x : obj k₁) (y : obj ℓ₁),
    map (SegalGammaOp.smashMap f g) (mul x y) = mul (map f x) (map g y)
  /-- Left unitality along `SegalGammaOp.smashLeftUnitor`. -/
  one_mul : ∀ {ℓ : ℕ} (y : obj ℓ),
    map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom (mul one y) = y
  /-- Right unitality along `SegalGammaOp.smashRightUnitor`. -/
  mul_one : ∀ {k : ℕ} (x : obj k),
    map (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).hom (mul x one) = x
  /-- Associativity along `SegalGammaOp.smashAssociator`. -/
  mul_assoc : ∀ {k ℓ m : ℕ} (x : obj k) (y : obj ℓ) (z : obj m),
    map (SegalGammaOp.smashAssociator (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)
      (SegalGammaOp.mk m)).hom (mul (mul x y) z) = mul x (mul y z)

attribute [simp, grind =] SAlgebra.mul_zero_left SAlgebra.mul_zero_right
  SAlgebra.one_mul SAlgebra.mul_one

/-- Morphisms of $\mathbb{S}$-algebras preserving the unit and smash multiplication. -/
@[ext] structure SAlgebra.Hom (A B : SAlgebra.{u}) : Type u where
  /-- Underlying morphism of $\mathbb{S}$-modules. -/
  toHom : A.toSModule ⟶ B.toSModule
  /-- Preservation of the unit element at level $1$. -/
  map_one : toHom.app 1 A.one = B.one
  /-- Compatibility with smash multiplication at all arities. -/
  map_mul : ∀ {k ℓ : ℕ} (x : A.obj k) (y : A.obj ℓ),
    toHom.app (k * ℓ) (A.mul x y) = B.mul (toHom.app k x) (toHom.app ℓ y)

namespace SAlgebra

/-- Category structure on $\mathbb{S}$-algebras under composition of underlying
$\mathbb{S}$-module morphisms. -/
instance instLargeCategory : LargeCategory SAlgebra.{u} where
  Hom := SAlgebra.Hom; id A := ⟨𝟙 A.toSModule, rfl, fun _ _ ↦ rfl⟩
  comp φ ψ := ⟨φ.toHom ≫ ψ.toHom, by simp [φ.map_one, ψ.map_one],
    fun x y ↦ by simp [φ.map_mul, ψ.map_mul]⟩

/-- Underlying $\mathbb{S}$-module morphism of the identity in `SAlgebra`. -/
@[simp, grind =] lemma id_toHom (A : SAlgebra.{u}) :
    (𝟙 A : A ⟶ A).toHom = 𝟙 A.toSModule := rfl

/-- Underlying $\mathbb{S}$-module morphism of a composite in `SAlgebra`. -/
@[simp, grind =] lemma comp_toHom {A B C : SAlgebra.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).toHom = φ.toHom ≫ ψ.toHom := rfl

end SAlgebra

/-- Commutativity predicate on an $\mathbb{S}$-algebra with respect to
`SegalGammaOp.smashBraiding`. -/
def IsCommSAlgebra (A : SAlgebra.{u}) : Prop :=
  ∀ {k ℓ : ℕ} (x : A.obj k) (y : A.obj ℓ),
    A.map (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom
      (A.mul x y) = A.mul y x

/-- Definitional unfolding of `IsCommSAlgebra`. -/
lemma isCommSAlgebra_def (A : SAlgebra.{u}) :
    IsCommSAlgebra A = ∀ {k ℓ : ℕ} (x : A.obj k) (y : A.obj ℓ),
      A.map (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom
        (A.mul x y) = A.mul y x := rfl

/-- Equivalence unfolding `IsCommSAlgebra` into braiding invariance of smash multiplication. -/
@[simp, grind =] lemma isCommSAlgebra_iff (A : SAlgebra.{u}) :
    IsCommSAlgebra A ↔ ∀ {k ℓ : ℕ} (x : A.obj k) (y : A.obj ℓ),
      A.map (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom
        (A.mul x y) = A.mul y x := Iff.rfl

/-- Canonical $\mathbb{S}$-module morphism
$A \longrightarrow \underline{\mathrm{Hom}}_{\mathbb{S}}(A, A)$ induced by left smash
multiplication in $A$. -/
def SAlgebra.mulToInternalHom (A : SAlgebra.{u}) :
    A.toSModule ⟶ A.toSModule.internalHom A.toSModule :=
  SModule.homMk
    (fun k x ↦ SModule.homMk (fun ℓ y ↦ A.mul x y) (fun _ ↦ A.mul_zero_right x)
      (fun {ℓ₁ ℓ₂} g (y : A.obj ℓ₁) ↦ by
        change A.mul x (A.map g y) =
          A.map (SegalGammaOp.smashMap (𝟙 (SegalGammaOp.mk k)) g) (A.mul x y)
        rw [A.mul_naturality, A.map_id]))
    (fun _ ↦ SModule.hom_ext fun _ y ↦ A.mul_zero_left y)
    (fun {k₁ k₂} f x ↦ SModule.hom_ext fun ℓ y ↦ by
      change A.mul (A.map f x) y =
        A.map (SegalGammaOp.smashMap f (𝟙 (SegalGammaOp.mk ℓ))) (A.mul x y)
      rw [A.mul_naturality, A.map_id])

/-- Evaluation of `SAlgebra.mulToInternalHom` acts as left smash multiplication. -/
@[simp, grind =] lemma SAlgebra.mulToInternalHom_app (A : SAlgebra.{u}) (k : ℕ) (x : A.obj k)
    (ℓ : ℕ) (y : A.obj ℓ) :
    ((A.mulToInternalHom.app k x : A.toSModule ⟶ A.toSModule.shift k)).app ℓ y = A.mul x y := rfl

/-- Smash product of elements in the sphere $\mathbb{S}$-module $\mathbb{S}$. -/
def sphereMul {k ℓ : ℕ} (x : Fin (k + 1)) (y : Fin (ℓ + 1)) : Fin (k * ℓ + 1) :=
  SegalGammaOp.smashMap (SegalGammaOp.elemMap x) (SegalGammaOp.elemMap y)
    (SegalGammaOp.smashPair 0 0)

/-- Definitional unfolding of `sphereMul`. -/
lemma sphereMul_def {k ℓ : ℕ} (x : Fin (k + 1)) (y : Fin (ℓ + 1)) :
    sphereMul x y = SegalGammaOp.smashMap (SegalGammaOp.elemMap x) (SegalGammaOp.elemMap y)
      (SegalGammaOp.smashPair 0 0) := rfl

/-- Left basepoint absorption for `sphereMul`. -/
@[simp, grind =] lemma sphereMul_zero_left {k ℓ : ℕ} (y : Fin (ℓ + 1)) :
    sphereMul (0 : Fin (k + 1)) y = 0 := by
  rw [sphereMul_def, SegalGammaOp.elemMap_zero_eq_zeroHom, SegalGammaOp.smashMap_zeroHom_left,
    SegalGammaOp.zeroHom_apply]

/-- Right basepoint absorption for `sphereMul`. -/
@[simp, grind =] lemma sphereMul_zero_right {k ℓ : ℕ} (x : Fin (k + 1)) :
    sphereMul x (0 : Fin (ℓ + 1)) = 0 := by
  rw [sphereMul_def, SegalGammaOp.elemMap_zero_eq_zeroHom, SegalGammaOp.smashMap_zeroHom_right,
    SegalGammaOp.zeroHom_apply]

/-- On non-basepoint elements, `sphereMul` agrees with `SegalGammaOp.smashPair`. -/
@[simp, grind =] lemma sphereMul_succ_succ {k ℓ : ℕ} (i : Fin k) (j : Fin ℓ) :
    sphereMul i.succ j.succ = SegalGammaOp.smashPair i j :=
  SegalGammaOp.smashMap_smashPair_of_succ_succ _ _ rfl rfl

/-- Bifunctorial naturality of `sphereMul` with respect to `SegalGammaOp.smashMap`. -/
lemma sphereMul_naturality {k₁ k₂ ℓ₁ ℓ₂ : ℕ}
    (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk k₂) (g : SegalGammaOp.mk ℓ₁ ⟶ SegalGammaOp.mk ℓ₂)
    (x : Fin (k₁ + 1)) (y : Fin (ℓ₁ + 1)) :
    SegalGammaOp.smashMap f g (sphereMul x y) = sphereMul (f x) (g y) := by
  change (SegalGammaOp.smashMap (SegalGammaOp.elemMap x) (SegalGammaOp.elemMap y) ≫
    SegalGammaOp.smashMap f g) (SegalGammaOp.smashPair 0 0) = _
  rw [← SegalGammaOp.smashMap_comp, SegalGammaOp.elemMap_comp, SegalGammaOp.elemMap_comp]; rfl

/-- Left unitality of `sphereMul` along `SegalGammaOp.smashLeftUnitor`. -/
lemma sphereMul_one_left {ℓ : ℕ} (y : Fin (ℓ + 1)) :
    (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom (sphereMul (0 : Fin 1).succ y) = y :=
  Fin.cases (by simp)
    (fun _ ↦ by rw [sphereMul_succ_succ, SegalGammaOp.smashLeftUnitor_hom_smashPair]) y

/-- Right unitality of `sphereMul` along `SegalGammaOp.smashRightUnitor`. -/
lemma sphereMul_one_right {k : ℕ} (x : Fin (k + 1)) :
    (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).hom (sphereMul x (0 : Fin 1).succ) = x :=
  Fin.cases (by simp)
    (fun _ ↦ by rw [sphereMul_succ_succ, SegalGammaOp.smashRightUnitor_hom_smashPair]) x

/-- Associativity of `sphereMul` along `SegalGammaOp.smashAssociator`. -/
lemma sphereMul_assoc {k ℓ m : ℕ} (x : Fin (k + 1)) (y : Fin (ℓ + 1)) (z : Fin (m + 1)) :
    (SegalGammaOp.smashAssociator (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ) (SegalGammaOp.mk m)).hom
      (sphereMul (sphereMul x y) z) = sphereMul x (sphereMul y z) :=
  Fin.cases (by simp) (fun i ↦ Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun r ↦ by
    rw [sphereMul_succ_succ, SegalGammaOp.smashPair_def i j, sphereMul_succ_succ,
      SegalGammaOp.smashAssociator_hom_smashPair, sphereMul_succ_succ,
      SegalGammaOp.smashPair_def j r, sphereMul_succ_succ]) z) y) x

/-- Commutativity of `sphereMul` along `SegalGammaOp.smashBraiding`. -/
lemma sphereMul_braiding {k ℓ : ℕ} (x : Fin (k + 1)) (y : Fin (ℓ + 1)) :
    (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom (sphereMul x y) =
      sphereMul y x :=
  Fin.cases (by simp) (fun _ ↦ Fin.cases (by simp) (fun _ ↦ by
    rw [sphereMul_succ_succ, SegalGammaOp.smashBraiding_hom_smashPair, sphereMul_succ_succ]) y) x

/-- The sphere $\mathbb{S}$-module $\mathbb{S}$ equipped with its canonical $\mathbb{S}$-algebra
structure. -/
def sphereSAlgebra : SAlgebra.{0} where
  toSModule := sphereSModule; one := (0 : Fin 1).succ; mul x y := sphereMul x y
  mul_zero_left := sphereMul_zero_left; mul_zero_right := sphereMul_zero_right
  mul_naturality := sphereMul_naturality; one_mul := sphereMul_one_left
  mul_one := sphereMul_one_right; mul_assoc := sphereMul_assoc

/-- Underlying $\mathbb{S}$-module of `sphereSAlgebra` is `sphereSModule`. -/
@[simp, grind =] lemma sphereSAlgebra_toSModule : sphereSAlgebra.toSModule = sphereSModule := rfl

/-- The sphere $\mathbb{S}$-algebra $\mathbb{S}$ is commutative. -/
theorem isCommSAlgebra_sphereSAlgebra : IsCommSAlgebra sphereSAlgebra := sphereMul_braiding

/-- Smash multiplication on `SpmElem` multiplying signs in `SignType` and indices via
`sphereMul`. -/
def SpmElem.mul {k ℓ : ℕ} : SpmElem k → SpmElem ℓ → SpmElem (k * ℓ)
  | SpmElem.zero, _ | _, SpmElem.zero => SpmElem.zero
  | SpmElem.pos i, SpmElem.pos j | SpmElem.neg i, SpmElem.neg j =>
      SpmElem.mkSign 1 (SegalGammaOp.smashPair i j)
  | SpmElem.pos i, SpmElem.neg j | SpmElem.neg i, SpmElem.pos j =>
      SpmElem.mkSign (-1) (SegalGammaOp.smashPair i j)

/-- Compatibility of `SpmElem.mul` with `SpmElem.mkSign`, `SignType` multiplication, and
`sphereMul`. -/
@[simp, grind =] lemma SpmElem.mul_mkSign {k ℓ : ℕ} (c₁ c₂ : SignType) (x : Fin (k + 1))
    (y : Fin (ℓ + 1)) :
    SpmElem.mul (SpmElem.mkSign c₁ x) (SpmElem.mkSign c₂ y) =
      SpmElem.mkSign (c₁ * c₂) (sphereMul x y) := by
  refine Fin.cases (by simp [SpmElem.mul]) (fun _ ↦ ?_) x
  refine Fin.cases (by rcases c₁.trichotomy with rfl | rfl | rfl <;> simp [SpmElem.mul])
    (fun _ ↦ ?_) y
  rcases c₁.trichotomy with rfl | rfl | rfl <;>
    rcases c₂.trichotomy with rfl | rfl | rfl <;> simp [SpmElem.mul]

/-- The spherical monoid algebra $\mathbb{S}[\pm 1]$ as an $\mathbb{S}$-algebra. -/
def spmSAlgebra : SAlgebra.{0} where
  toSModule := spmSModule; one := SpmElem.pos 0; mul w₁ w₂ := SpmElem.mul w₁ w₂
  mul_zero_left _ := rfl; mul_zero_right w := by cases w <;> rfl
  mul_naturality f g w₁ w₂ := by
    obtain ⟨c₁, x, rfl⟩ := SpmElem.exists_mkSign w₁; obtain ⟨c₂, y, rfl⟩ := SpmElem.exists_mkSign w₂
    change SpmElem.map (SegalGammaOp.smashMap f g)
        (SpmElem.mul (SpmElem.mkSign c₁ x) (SpmElem.mkSign c₂ y)) =
      SpmElem.mul (SpmElem.map f (SpmElem.mkSign c₁ x)) (SpmElem.map g (SpmElem.mkSign c₂ y))
    rw [SpmElem.mul_mkSign, SpmElem.map_mkSign, SpmElem.map_mkSign, SpmElem.map_mkSign,
      SpmElem.mul_mkSign]
    exact congrArg (SpmElem.mkSign _) (sphereMul_naturality f g x y)
  one_mul w := by
    obtain ⟨c, y, rfl⟩ := SpmElem.exists_mkSign w
    change SpmElem.map _ (SpmElem.mul (SpmElem.mkSign 1 (0 : Fin 1).succ) (SpmElem.mkSign c y)) = _
    rw [SpmElem.mul_mkSign, SpmElem.map_mkSign, one_mul]; exact congrArg _ (sphereMul_one_left y)
  mul_one w := by
    obtain ⟨c, x, rfl⟩ := SpmElem.exists_mkSign w
    change SpmElem.map _ (SpmElem.mul (SpmElem.mkSign c x) (SpmElem.mkSign 1 (0 : Fin 1).succ)) = _
    rw [SpmElem.mul_mkSign, SpmElem.map_mkSign, mul_one]; exact congrArg _ (sphereMul_one_right x)
  mul_assoc w₁ w₂ w₃ := by
    obtain ⟨c₁, x, rfl⟩ := SpmElem.exists_mkSign w₁; obtain ⟨c₂, y, rfl⟩ := SpmElem.exists_mkSign w₂
    obtain ⟨c₃, z, rfl⟩ := SpmElem.exists_mkSign w₃
    change SpmElem.map _ (SpmElem.mul (SpmElem.mul (SpmElem.mkSign c₁ x) (SpmElem.mkSign c₂ y))
        (SpmElem.mkSign c₃ z)) =
      SpmElem.mul (SpmElem.mkSign c₁ x) (SpmElem.mul (SpmElem.mkSign c₂ y) (SpmElem.mkSign c₃ z))
    rw [SpmElem.mul_mkSign, SpmElem.mul_mkSign, SpmElem.mul_mkSign, SpmElem.mul_mkSign,
      SpmElem.map_mkSign, mul_assoc]
    exact congrArg (SpmElem.mkSign _) (sphereMul_assoc x y z)

/-- Underlying $\mathbb{S}$-module of `spmSAlgebra` is `spmSModule`. -/
@[simp, grind =] lemma spmSAlgebra_toSModule : spmSAlgebra.toSModule = spmSModule := rfl

/-- The spherical monoid $\mathbb{S}$-algebra $\mathbb{S}[\pm 1]$ is commutative. -/
theorem isCommSAlgebra_spmSAlgebra : IsCommSAlgebra spmSAlgebra := fun {k ℓ} w₁ w₂ ↦ by
  obtain ⟨c₁, x, rfl⟩ := SpmElem.exists_mkSign w₁; obtain ⟨c₂, y, rfl⟩ := SpmElem.exists_mkSign w₂
  change SpmElem.map (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom
      (SpmElem.mul (SpmElem.mkSign c₁ x) (SpmElem.mkSign c₂ y)) =
    SpmElem.mul (SpmElem.mkSign c₂ y) (SpmElem.mkSign c₁ x)
  rw [SpmElem.mul_mkSign, SpmElem.map_mkSign, SpmElem.mul_mkSign, mul_comm c₁ c₂]
  exact congrArg (SpmElem.mkSign _) (sphereMul_braiding x y)

/-- Eilenberg--MacLane $\mathbb{S}$-algebra $HR$ of a semiring $R$, with smash multiplication
$(x \wedge y)_{(i, j)} = x_i y_j$. -/
def emSAlgebra (R : Type u) [Semiring R] : SAlgebra.{u} where
  toSModule := emSModule R; one _ := 1
  mul (x : Fin _ → R) (y : Fin _ → R) p :=
    x (finProdFinEquiv.symm p).1 * y (finProdFinEquiv.symm p).2
  mul_zero_left _ := funext fun _ ↦ zero_mul _; mul_zero_right _ := funext fun _ ↦ mul_zero _
  mul_naturality {k₁ k₂ ℓ₁ ℓ₂} f g (x : Fin k₁ → R) (y : Fin ℓ₁ → R) := funext fun p ↦ by
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    change (∑ q : Fin (k₁ * ℓ₁), if SegalGammaOp.smashMap f g q.succ =
          (finProdFinEquiv (i₂, j₂)).succ then
            x (finProdFinEquiv.symm q).1 * y (finProdFinEquiv.symm q).2 else 0) =
      (∑ i₁ : Fin k₁,
          if f i₁.succ = (finProdFinEquiv.symm (finProdFinEquiv (i₂, j₂))).1.succ then x i₁
          else 0) *
        ∑ j₁ : Fin ℓ₁,
          if g j₁.succ = (finProdFinEquiv.symm (finProdFinEquiv (i₂, j₂))).2.succ then y j₁ else 0
    rw [Equiv.symm_apply_apply, Finset.sum_mul, ← finProdFinEquiv.sum_comp]
    simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    change (if SegalGammaOp.smashMap f g (SegalGammaOp.smashPair i₁ j₁) =
        SegalGammaOp.smashPair i₂ j₂ then x i₁ * y j₁ else 0) = _
    rcases Fin.eq_zero_or_eq_succ (f i₁.succ) with hfi | ⟨i', hfi⟩
    · simp [SegalGammaOp.smashMap_smashPair_of_left_zero f g j₁ hfi, hfi, (Fin.succ_ne_zero _).symm,
        (SegalGammaOp.smashPair_ne_zero _ _).symm]
    · rcases Fin.eq_zero_or_eq_succ (g j₁.succ) with hgj | ⟨j', hgj⟩
      · simp [SegalGammaOp.smashMap_smashPair_of_right_zero f g i₁ hgj, hgj,
          (Fin.succ_ne_zero _).symm, (SegalGammaOp.smashPair_ne_zero _ _).symm]
      · simp only [SegalGammaOp.smashMap_smashPair_of_succ_succ f g hfi hgj, hfi, hgj,
          SegalGammaOp.smashPair_inj, Fin.succ_inj]
        split_ifs <;> simp_all
  one_mul {ℓ} y := funext fun j ↦ by
    let e := finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin ℓ) (Fin 1))
    have hf (p : Fin (1 * ℓ)) :
        (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom p.succ = (e p).succ := by
      obtain ⟨⟨i, j'⟩, rfl⟩ := finProdFinEquiv.surjective p; rw [Subsingleton.elim i 0]
      simpa [e, SegalGammaOp.smashPair_def] using
        SegalGammaOp.smashLeftUnitor_hom_smashPair (SegalGammaOp.mk ℓ) 0 j'
    exact (emMapFun_of_equiv e hf _ j).trans (by simp [e])
  mul_one {k} x := funext fun i ↦ by
    let e := finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin k) (Fin 1))
    have hf (p : Fin (k * 1)) :
        (SegalGammaOp.smashRightUnitor (SegalGammaOp.mk k)).hom p.succ = (e p).succ := by
      obtain ⟨⟨i', j⟩, rfl⟩ := finProdFinEquiv.surjective p; rw [Subsingleton.elim j 0]
      simpa [e, SegalGammaOp.smashPair_def] using
        SegalGammaOp.smashRightUnitor_hom_smashPair (SegalGammaOp.mk k) i' 0
    exact (emMapFun_of_equiv e hf _ i).trans (by simp [e])
  mul_assoc {k ℓ m} x y z := funext fun p ↦ by
    let e : Fin (k * ℓ * m) ≃ Fin (k * (ℓ * m)) :=
      finProdFinEquiv.symm.trans (((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin m))).trans
        (Equiv.prodAssoc (Fin k) (Fin ℓ) (Fin m))).trans
          ((Equiv.refl (Fin k)).prodCongr finProdFinEquiv |>.trans finProdFinEquiv))
    have hf (q : Fin (k * ℓ * m)) :
        (SegalGammaOp.smashAssociator (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)
          (SegalGammaOp.mk m)).hom q.succ = (e q).succ := by
      obtain ⟨⟨ij, r⟩, rfl⟩ := finProdFinEquiv.surjective q
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Equiv.prodAssoc_apply, Equiv.symm_apply_apply]
      exact SegalGammaOp.smashAssociator_hom_smashPair (SegalGammaOp.mk k)
        (SegalGammaOp.mk ℓ) (SegalGammaOp.mk m) i j r
    obtain ⟨⟨i, jr⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective jr
    exact (emMapFun_of_equiv e hf _ _).trans (by simp [e, mul_assoc])

/-- Underlying $\mathbb{S}$-module of `emSAlgebra` is `emSModule`. -/
@[simp, grind =] lemma emSAlgebra_toSModule (R : Type u) [Semiring R] :
    (emSAlgebra R).toSModule = emSModule R := rfl

/-- Evaluation of smash multiplication in `emSAlgebra` at a product index. -/
@[simp, grind =] lemma emSAlgebra_mul_finProdFinEquiv {R : Type u} [Semiring R] {k ℓ : ℕ}
    (x : Fin k → R) (y : Fin ℓ → R) (i : Fin k) (j : Fin ℓ) :
    (emSAlgebra R).mul x y (finProdFinEquiv (i, j)) = x i * y j := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 *
    y (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = x i * y j
  rw [Equiv.symm_apply_apply]

private lemma emSAlgebra_map_braiding {R : Type u} [Semiring R] {k ℓ : ℕ}
    (x : Fin k → R) (y : Fin ℓ → R) (j : Fin ℓ) (i : Fin k) :
    (emSAlgebra R).map (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom
        ((emSAlgebra R).mul x y) (finProdFinEquiv (j, i)) = x i * y j := by
  let e : Fin (k * ℓ) ≃ Fin (ℓ * k) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin k) (Fin ℓ)).trans finProdFinEquiv)
  have hf (p : Fin (k * ℓ)) :
      (SegalGammaOp.smashBraiding (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ)).hom p.succ =
        (e p).succ := by
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective p
    dsimp only [e]; simp only [Equiv.trans_apply, Equiv.prodComm_apply, Equiv.symm_apply_apply]
    exact SegalGammaOp.smashBraiding_hom_smashPair (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ) i' j'
  exact (emMapFun_of_equiv e hf ((emSAlgebra R).mul x y) (finProdFinEquiv (j, i))).trans
    (by simp [e])

/-- For any commutative semiring $R$, $HR$ is a commutative $\mathbb{S}$-algebra. -/
theorem isCommSAlgebra_emSAlgebra (R : Type u) [CommSemiring R] :
    IsCommSAlgebra (emSAlgebra R) := by
  intro k ℓ (x : Fin k → R) (y : Fin ℓ → R); refine funext fun p ↦ ?_
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  exact (emSAlgebra_map_braiding x y j i).trans
    ((mul_comm (x i) (y j)).trans (emSAlgebra_mul_finProdFinEquiv y x j i).symm)

/-- Non-vacuity witness for `IsCommSAlgebra`: the sphere $\mathbb{S}$-algebra has a nontrivial
level-$1$ carrier and is commutative. -/
theorem exists_isCommSAlgebra :
    ∃ (A : SAlgebra.{0}), Nontrivial (A.obj 1) ∧ IsCommSAlgebra A :=
  ⟨sphereSAlgebra, ⟨⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one⟩⟩, isCommSAlgebra_sphereSAlgebra⟩

/-- At level $1_+$, the Eilenberg--MacLane $\mathbb{S}$-algebra $H(\mathrm{End}_+(\mathbb{Z} \times
\mathbb{Z}))$ is nontrivial. -/
theorem nontrivial_emSAlgebra_end_int_prod :
    Nontrivial ((emSAlgebra (AddMonoid.End (ℤ × ℤ))).obj 1) :=
  ⟨⟨(0 : Fin 1 → _), (fun _ ↦ 1 : Fin 1 → _), fun h ↦
    zero_ne_one (congrArg (fun f : AddMonoid.End (ℤ × ℤ) ↦ (f (1, 0)).1) (congrFun h 0))⟩⟩

/-- For the noncommutative additive endomorphism ring $R = \mathrm{End}_+(\mathbb{Z} \times
\mathbb{Z})$, the Eilenberg--MacLane $\mathbb{S}$-algebra $HR$ is not commutative. -/
theorem not_isCommSAlgebra_emSAlgebra_end_int_prod :
    ¬ IsCommSAlgebra (emSAlgebra (AddMonoid.End (ℤ × ℤ))) := fun hcomm ↦ by
  let e₁ : AddMonoid.End (ℤ × ℤ) := (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)
  let e₂ : AddMonoid.End (ℤ × ℤ) := (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.snd ℤ ℤ)
  have heq := congrFun (hcomm (k := 1) (ℓ := 1) (fun _ ↦ e₁) (fun _ ↦ e₂))
    (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)))
  rw [emSAlgebra_map_braiding, emSAlgebra_mul_finProdFinEquiv] at heq
  exact one_ne_zero (congrArg (fun f : AddMonoid.End (ℤ × ℤ) ↦ (f (0, 1)).1) heq)

/-- Non-tautology witness for `IsCommSAlgebra` via `AddMonoid.End` on $\mathbb{Z} \times
\mathbb{Z}$. -/
theorem exists_not_isCommSAlgebra :
    ∃ (A : SAlgebra.{0}), Nontrivial (A.obj 1) ∧ ¬ IsCommSAlgebra A :=
  ⟨emSAlgebra (AddMonoid.End (ℤ × ℤ)), nontrivial_emSAlgebra_end_int_prod,
    not_isCommSAlgebra_emSAlgebra_end_int_prod⟩

/-- Level-$k$ evaluation of the canonical map $\mathbb{S}[\pm 1](k_+) \to HR(k_+)$ into any ring
$R$. -/
def SpmElem.toEm (R : Type*) [Ring R] {k : ℕ} : SpmElem k → (Fin k → R)
  | SpmElem.zero => 0
  | SpmElem.pos i => fun i' ↦ if i = i' then 1 else 0
  | SpmElem.neg i => fun i' ↦ if i = i' then -1 else 0

/-- `SpmElem.toEm` sends `SpmElem.zero` to the zero tuple. -/
@[simp, grind =] lemma SpmElem.toEm_zero (R : Type*) [Ring R] {k : ℕ} :
    SpmElem.toEm R (SpmElem.zero : SpmElem k) = 0 := rfl

/-- Evaluation of `SpmElem.toEm` on elements constructed via `SpmElem.mkSign`. -/
@[simp, grind =] lemma SpmElem.toEm_mkSign (R : Type*) [Ring R] {k : ℕ} (c : SignType)
    (x : Fin (k + 1)) (i' : Fin k) :
    SpmElem.toEm R (SpmElem.mkSign c x) i' = if x = i'.succ then (c : R) else 0 :=
  Fin.cases (by simp [SpmElem.toEm, (Fin.succ_ne_zero _).symm])
    (fun _ ↦ by rcases c.trichotomy with rfl | rfl | rfl <;> simp [SpmElem.toEm, Fin.succ_inj]) x

/-- Canonical $\mathbb{S}$-algebra morphism $\mathbb{S}[\pm 1] \longrightarrow HR$ induced by
$\{-1, 0, 1\} \to R$ for any small ring $R$. -/
def spmToEmSAlgebraHom (R : Type) [Ring R] : SAlgebra.Hom spmSAlgebra (emSAlgebra R) where
  toHom := SModule.homMk (fun _ w ↦ SpmElem.toEm R w) (fun _ ↦ rfl)
    (fun {k ℓ} f w ↦ funext fun j ↦ by
      obtain ⟨c, x, rfl⟩ := SpmElem.exists_mkSign w
      change SpmElem.toEm R (SpmElem.map f (SpmElem.mkSign c x)) j =
        emMapFun f (SpmElem.toEm R (SpmElem.mkSign c x)) j
      rw [SpmElem.map_mkSign, SpmElem.toEm_mkSign, emMapFun_def]
      refine Fin.cases (by simp [(Fin.succ_ne_zero _).symm]) (fun i ↦ ?_) x
      rw [Finset.sum_eq_single i]
      · simp [SpmElem.toEm_mkSign]
      · intro i' _ hii'; rw [SpmElem.toEm_mkSign]; simp [Fin.succ_inj, hii'.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
  map_one := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  map_mul {k ℓ} w₁ w₂ := funext fun p ↦ by
    obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨c₁, x, rfl⟩ := SpmElem.exists_mkSign w₁; obtain ⟨c₂, y, rfl⟩ := SpmElem.exists_mkSign w₂
    change SpmElem.toEm R (SpmElem.mul (SpmElem.mkSign c₁ x) (SpmElem.mkSign c₂ y))
        (finProdFinEquiv (i', j')) =
      (emSAlgebra R).mul (SpmElem.toEm R (SpmElem.mkSign c₁ x))
        (SpmElem.toEm R (SpmElem.mkSign c₂ y)) (finProdFinEquiv (i', j'))
    rw [emSAlgebra_mul_finProdFinEquiv, SpmElem.mul_mkSign, SpmElem.toEm_mkSign,
      SpmElem.toEm_mkSign, SpmElem.toEm_mkSign, SignType.coe_mul]
    refine Fin.cases (by simp [(Fin.succ_ne_zero _).symm]) (fun i ↦ ?_) x
    refine Fin.cases (by simp [(Fin.succ_ne_zero _).symm]) (fun j ↦ ?_) y
    rw [sphereMul_succ_succ]
    change (if SegalGammaOp.smashPair i j = SegalGammaOp.smashPair i' j' then _ else 0) = _
    simp only [SegalGammaOp.smashPair_inj, Fin.succ_inj]; split_ifs <;> simp_all

/-- Level-$k$ action of `spmToEmSAlgebraHom` evaluates `SpmElem.toEm`. -/
@[simp, grind =] lemma spmToEmSAlgebraHom_toHom_app (R : Type) [Ring R] (k : ℕ) (w : SpmElem k) :
    (spmToEmSAlgebraHom R).toHom.app k w = SpmElem.toEm R w := rfl

/-- Canonical $\mathbb{S}$-algebra morphism $\mathbb{S}[\pm 1] \longrightarrow H\mathbb{Z}$. -/
def spmToIntSAlgebraHom : SAlgebra.Hom spmSAlgebra (emSAlgebra ℤ) := spmToEmSAlgebraHom ℤ

/-- Canonical $\mathbb{S}$-algebra morphism $\mathbb{S}[\pm 1] \longrightarrow H\mathbb{R}$. -/
noncomputable def spmToRealSAlgebraHom : SAlgebra.Hom spmSAlgebra (emSAlgebra ℝ) :=
  spmToEmSAlgebraHom ℝ

end SAlgebras

section NormSubmodules

universe u

/-- $\ell^1$-norm bound predicate $\sum_{i=0}^{k-1} \|x_i\| \le r$ on a tuple in a seminormed
additive commutative group $A$. -/
def IsNormBounded {A : Type u} [SeminormedAddCommGroup A] (r : ℝ) {k : ℕ} (x : Fin k → A) : Prop :=
  ∑ i : Fin k, ‖x i‖ ≤ r

/-- Definitional unfolding of `IsNormBounded`. -/
lemma isNormBounded_def {A : Type u} [SeminormedAddCommGroup A] (r : ℝ) {k : ℕ} (x : Fin k → A) :
    IsNormBounded r x = (∑ i : Fin k, ‖x i‖ ≤ r) := rfl

/-- Equivalence unfolding `IsNormBounded` into the $\ell^1$-norm inequality. -/
@[simp, grind =] lemma isNormBounded_iff {A : Type u} [SeminormedAddCommGroup A] (r : ℝ) {k : ℕ}
    (x : Fin k → A) : IsNormBounded r x ↔ ∑ i : Fin k, ‖x i‖ ≤ r := Iff.rfl

/-- In $\mathbb{R}^2$, the tuple $(1, -1)$ satisfies the $\ell^1$-norm bound $2$. -/
theorem isNormBounded_two_one_neg_one_real :
    IsNormBounded 2 (Fin.cases (1 : ℝ) fun _ : Fin 1 ↦ (-1 : ℝ)) := by
  rw [isNormBounded_iff, sum_fin_two]; change ‖(1 : ℝ)‖ + ‖(-1 : ℝ)‖ ≤ 2; norm_num

/-- In $\mathbb{R}^2$, the tuple $(2, 2)$ does not satisfy the $\ell^1$-norm bound $2$. -/
theorem not_isNormBounded_two_two_two_real : ¬ IsNormBounded 2 (fun _ : Fin 2 ↦ (2 : ℝ)) := by
  rw [isNormBounded_iff, sum_fin_two]; norm_num

/-- Non-vacuity witness for `IsNormBounded` on distinct real coordinates $(1, -1)$ at $r = 2$. -/
theorem exists_isNormBounded_real : ∃ x : Fin 2 → ℝ, x 0 ≠ x 1 ∧ IsNormBounded 2 x :=
  ⟨Fin.cases (1 : ℝ) fun _ : Fin 1 ↦ (-1 : ℝ), by change (1 : ℝ) ≠ -1; norm_num,
    isNormBounded_two_one_neg_one_real⟩

/-- Non-tautology witness for `IsNormBounded`: $(2, 2) \in \mathbb{R}^2$ violates the bound $2$. -/
theorem exists_not_isNormBounded_real : ∃ x : Fin 2 → ℝ, ¬ IsNormBounded 2 x :=
  ⟨fun _ ↦ 2, not_isNormBounded_two_two_two_real⟩

namespace IsNormBounded

/-- The zero tuple satisfies `IsNormBounded` for any $r \ge 0$. -/
lemma zero {A : Type u} [SeminormedAddCommGroup A] {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    IsNormBounded r (0 : Fin k → A) := by simpa [isNormBounded_iff] using hr

/-- Any radius witnessing `IsNormBounded` is nonnegative. -/
lemma nonneg {A : Type u} [SeminormedAddCommGroup A] {r : ℝ} {k : ℕ} {x : Fin k → A}
    (hx : IsNormBounded r x) : 0 ≤ r := (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i)).trans hx

/-- Monotonicity of `IsNormBounded` with respect to the radius bound $r$. -/
lemma mono {A : Type u} [SeminormedAddCommGroup A] {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) {k : ℕ}
    {x : Fin k → A} (hx : IsNormBounded r₁ x) : IsNormBounded r₂ x := hx.trans h

/-- Pointwise negation preserves `IsNormBounded`. -/
lemma neg {A : Type u} [SeminormedAddCommGroup A] {r : ℝ} {k : ℕ} {x : Fin k → A}
    (hx : IsNormBounded r x) : IsNormBounded r (fun i ↦ -(x i)) := by
  simpa [isNormBounded_iff] using hx

/-- Coordinatewise `SignType` actions preserve $\ell^1$-norm bounds. -/
theorem signAct {A : Type u} [SeminormedAddCommGroup A] {r : ℝ} {k : ℕ} (c : Fin k → SignType)
    {x : Fin k → A} (hx : IsNormBounded r x) : IsNormBounded r (fun i ↦ (c i).act (x i)) :=
  (Finset.sum_le_sum fun i _ ↦ SignType.norm_act_le (c i) (x i)).trans hx

/-- Fiber-sum pushforward `emMapFun` preserves $\ell^1$-norm bounds. -/
theorem emMapFun {A : Type u} [SeminormedAddCommGroup A] {r : ℝ} {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) {x : Fin k → A} (hx : IsNormBounded r x) :
    IsNormBounded r (_root_.emMapFun f x) := by
  rw [isNormBounded_iff]
  calc
    (∑ j : Fin ℓ, ‖_root_.emMapFun f x j‖)
      ≤ ∑ j : Fin ℓ, ∑ i : Fin k, ‖if f i.succ = j.succ then x i else 0‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ = ∑ i : Fin k, ∑ j : Fin ℓ, if f i.succ = j.succ then ‖x i‖ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
    _ ≤ ∑ i : Fin k, ‖x i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases Fin.eq_zero_or_eq_succ (f i.succ) with hfi | ⟨j₀, hfi⟩
        · simp [hfi, (Fin.succ_ne_zero _).symm]
        · rw [Finset.sum_eq_single j₀]; · simp [hfi]
          · intro j _ hj; simp [hfi, Fin.succ_inj, hj.symm]
          · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    _ ≤ r := hx

/-- Submultiplicativity of $\ell^1$-norm bounds under the smash multiplication of $HR$ for any
seminormed ring $R$. -/
theorem emSAlgebra_mul {R : Type u} [SeminormedRing R] {r₁ r₂ : ℝ} {k ℓ : ℕ}
    {x : Fin k → R} {y : Fin ℓ → R} (hx : IsNormBounded r₁ x) (hy : IsNormBounded r₂ y) :
    IsNormBounded (r₁ * r₂) ((emSAlgebra R).mul x y) := by
  change ∑ p : Fin (k * ℓ), ‖(emSAlgebra R).mul x y p‖ ≤ r₁ * r₂
  rw [← finProdFinEquiv.sum_comp]; simp only [Fintype.sum_prod_type, emSAlgebra_mul_finProdFinEquiv]
  calc
    (∑ i : Fin k, ∑ j : Fin ℓ, ‖x i * y j‖) ≤ ∑ i : Fin k, ∑ j : Fin ℓ, ‖x i‖ * ‖y j‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_mul_le (x i) (y j)
    _ = (∑ i : Fin k, ‖x i‖) * ∑ j : Fin ℓ, ‖y j‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ r₁ * r₂ := mul_le_mul hx hy (Finset.sum_nonneg fun j _ ↦ norm_nonneg (y j)) hx.nonneg

/-- Ratio-rescaled smash submultiplicativity $\|HR\|_{s / r}(k_+) \times \|HR\|_r(\ell_+) \to
\|HR\|_s((k \cdot \ell)_+)$ for $r > 0$. -/
theorem emSAlgebra_mul_div {R : Type u} [SeminormedRing R] {r s : ℝ} (hr : 0 < r) {k ℓ : ℕ}
    {x : Fin k → R} {y : Fin ℓ → R} (hx : IsNormBounded (s / r) x) (hy : IsNormBounded r y) :
    IsNormBounded s ((emSAlgebra R).mul x y) := by
  simpa [div_mul_cancel₀ s hr.ne'] using hx.emSAlgebra_mul hy

end IsNormBounded

/-- The $\ell^1$-norm sub-$\mathbb{S}[\pm 1]$-module $\|HA\|_r \subseteq HA$ of a seminormed
additive commutative group $A$ for $r \ge 0$. -/
def normSubSpmModule (A : Type u) [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r) :
    SubSpmModule (emSpmModule A) where
  carrier k := {x : (emSpmModule A).obj k | IsNormBounded r x}
  zero_mem' k := IsNormBounded.zero hr k
  map_mem' {_ _} f {_} hx := hx.emMapFun f
  neg_mem' hx := hx.neg

/-- Membership criterion for `normSubSpmModule` by the $\ell^1$-norm bound. -/
@[simp, grind =] lemma mem_normSubSpmModule_iff {A : Type u} [SeminormedAddCommGroup A] {r : ℝ}
    (hr : 0 ≤ r) {k : ℕ} {x : (emSpmModule A).obj k} :
    x ∈ (normSubSpmModule A r hr).carrier k ↔ ∑ i : Fin k, ‖x i‖ ≤ r := Iff.rfl

/-- Pointed level-$1$ equivalence $\|HA\|_r(1_+) \simeq \{a \in A \mid \|a\| \le r\}$. -/
def normSubObjOneEquiv (A : Type u) [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r) :
    (normSubSpmModule A r hr).toSpmModule.obj 1 ≃ {a : A // ‖a‖ ≤ r} :=
  ⟨fun x ↦ ⟨x.val 0, by
    have hx : ∑ i : Fin 1, ‖x.val i‖ ≤ r := x.property
    rwa [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hx⟩,
   fun a ↦ ⟨fun _ ↦ a.val, by
    change ∑ i : Fin 1, ‖a.val‖ ≤ r
    rw [Finset.univ_unique, Finset.sum_singleton]; exact a.property⟩,
   fun x ↦ Subtype.ext (funext fun i ↦ congrArg x.val (Subsingleton.elim 0 i)), fun _ ↦ rfl⟩

/-- Underlying value of `normSubObjOneEquiv` evaluates at coordinate $0$. -/
@[simp, grind =] lemma normSubObjOneEquiv_coe {A : Type u} [SeminormedAddCommGroup A] {r : ℝ}
    (hr : 0 ≤ r) (x : (normSubSpmModule A r hr).toSpmModule.obj 1) :
    (normSubObjOneEquiv A r hr x).val = x.val 0 := rfl

/-- Underlying value of the inverse of `normSubObjOneEquiv` is the constant $1$-tuple. -/
@[simp, grind =] lemma normSubObjOneEquiv_symm_coe {A : Type u} [SeminormedAddCommGroup A] {r : ℝ}
    (hr : 0 ≤ r) (a : {a : A // ‖a‖ ≤ r}) (i : Fin 1) :
    ((normSubObjOneEquiv A r hr).symm a).val i = a.val := rfl

/-- Monotonicity of $\|HA\|_r$ in the bound $r \ge 0$. -/
theorem normSubSpmModule_mono (A : Type u) [SeminormedAddCommGroup A] {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (h : r₁ ≤ r₂) :
    normSubSpmModule A r₁ hr₁ ≤ normSubSpmModule A r₂ hr₂ := fun _ _ hx ↦ hx.mono h

/-- Partial sum characterization in $\|HA\|_r$: a $k$-tuple of level-$1$ elements sums to $s$ in
$\|HA\|_r$ if and only if $\sum_j \|x_j\| \le r$ and $s = \sum_j x_j$. -/
theorem normSubSpmModule_isPartialSum_iff {A : Type u} [SeminormedAddCommGroup A] {r : ℝ}
    (hr : 0 ≤ r) {k : ℕ} (x : Fin k → (normSubSpmModule A r hr).toSModule.obj 1)
    (s : (normSubSpmModule A r hr).toSModule.obj 1) :
    (normSubSpmModule A r hr).toSModule.IsPartialSum x s ↔
      (∑ j : Fin k, ‖(x j).val 0‖ ≤ r) ∧ s.val 0 = ∑ j : Fin k, (x j).val 0 := by
  rw [SModule.subSModule_isPartialSum_iff]; refine ⟨fun ⟨z, hzm, hzj, hzs⟩ ↦ ?_, fun ⟨hb, hs⟩ ↦ ?_⟩
  · have hz_eq (j : Fin k) : z j = (x j).val 0 :=
      (congrFun (emSModule_map_coordProj k j z) 0).symm.trans (congrFun (hzj j) 0)
    have hzs' := (congrFun (emSModule_map_foldMap k z) 0).symm.trans (congrFun hzs 0)
    refine ⟨?_, hzs'.symm.trans (Finset.sum_congr rfl fun j _ ↦ hz_eq j)⟩
    change ∑ j : Fin k, ‖z j‖ ≤ r at hzm; simpa [hz_eq] using hzm
  · exact ⟨fun j ↦ (x j).val 0, hb,
      fun j ↦ (emSModule_map_coordProj k j _).trans (funext fun i ↦ by rw [Subsingleton.elim i 0]),
      (emSModule_map_foldMap k _).trans (funext fun i ↦ by rw [Subsingleton.elim i 0, hs])⟩

/-- On a normed additive commutative group $A$, $\|HA\|_0$ is the zero submodule. -/
theorem normSubSpmModule_eq_bot_of_zero (A : Type u) [NormedAddCommGroup A] :
    normSubSpmModule A 0 le_rfl = SubSpmModule.botSub (emSpmModule A) := by
  ext k x; rw [mem_normSubSpmModule_iff]; change (∑ i : Fin k, ‖x i‖ ≤ 0) ↔ x = (0 : Fin k → A)
  refine ⟨fun hx ↦ ?_, by rintro rfl; simp⟩
  have h0 := le_antisymm hx (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ norm_nonneg (x i)).mp h0
  exact funext fun i ↦ norm_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Integer floor invariance: for every real $r \ge 0$, $\|H\mathbb{Z}\|_r =
\|H\mathbb{Z}\|_{\lfloor r \rfloor_+}$. -/
theorem normSubSpmModule_int_eq_floor (r : ℝ) (hr : 0 ≤ r) :
    normSubSpmModule ℤ r hr = normSubSpmModule ℤ (⌊r⌋₊ : ℝ) (Nat.cast_nonneg _) := by
  ext k x; simp only [mem_normSubSpmModule_iff]
  have hcast : (∑ i : Fin k, ‖x i‖) = ((∑ i : Fin k, (x i).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast, ← Nat.le_floor_iff hr, Nat.cast_le]

/-- Preimage of $\|HB\|_r$ along $H\phi$ for a norm-preserving homomorphism $\phi : A \to+ B$ is
$\|HA\|_r$. -/
theorem normSubSpmModule_comap_of_norm_eq {A B : Type u} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] (φ : A →+ B) (hφ : ∀ a : A, ‖φ a‖ = ‖a‖) (r : ℝ) (hr : 0 ≤ r) :
    (normSubSpmModule B r hr).comap (emSpmMap φ) = normSubSpmModule A r hr := by
  ext k x; change (∑ i : Fin k, ‖φ (x i)‖ ≤ r) ↔ ∑ i : Fin k, ‖x i‖ ≤ r; simp [hφ]

/-- Canonical $\mathbb{S}$-module morphism
$\|HR\|_{s / r} \longrightarrow \underline{\mathrm{Hom}}_{\mathbb{S}}(\|HR\|_r, \|HR\|_s)$ induced
by smash multiplication for a seminormed ring $R$ and $r > 0$, $s \ge 0$. -/
noncomputable def normMulToInternalHom (R : Type u) [SeminormedRing R] {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) :
    (normSubSpmModule R (s / r) (div_nonneg hs hr.le)).toSModule ⟶
      ((normSubSpmModule R r hr.le).toSModule).internalHom (normSubSpmModule R s hs).toSModule :=
  SModule.homMk (fun k x ↦ SModule.homMk
      (fun _ y ↦ ⟨(emSAlgebra R).mul x.val y.val, x.property.emSAlgebra_mul_div hr y.property⟩)
      (fun _ ↦ Subtype.ext ((emSAlgebra R).mul_zero_right x.val))
      (fun g y ↦ Subtype.ext (by
        have h := (emSAlgebra R).mul_naturality (𝟙 (SegalGammaOp.mk k)) g x.val y.val
        rw [(emSAlgebra R).map_id k x.val] at h; exact h.symm)))
    (fun _ ↦ SModule.hom_ext fun _ y ↦ Subtype.ext ((emSAlgebra R).mul_zero_left y.val))
    (fun f x ↦ SModule.hom_ext fun ℓ y ↦ Subtype.ext (by
      have h := (emSAlgebra R).mul_naturality f (𝟙 (SegalGammaOp.mk ℓ)) x.val y.val
      rw [(emSAlgebra R).map_id ℓ y.val] at h; exact h.symm))

/-- Underlying value of `normMulToInternalHom` acts as smash multiplication in $HR$. -/
@[simp, grind =] lemma normMulToInternalHom_app (R : Type u) [SeminormedRing R] {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (k : ℕ)
    (x : (normSubSpmModule R (s / r) (div_nonneg hs hr.le)).toSModule.obj k) (ℓ : ℕ)
    (y : (normSubSpmModule R r hr.le).toSModule.obj ℓ) :
    ((((normMulToInternalHom R hr hs).app k x :
      (normSubSpmModule R r hr.le).toSModule ⟶
        ((normSubSpmModule R s hs).toSModule).shift k)).app ℓ y).val =
      (emSAlgebra R).mul x.val y.val := rfl

/-- Upgrade of `normMulToInternalHom` to an $\mathbb{S}[\pm 1]$-module morphism. -/
noncomputable def normMulToInternalSpmHom (R : Type u) [SeminormedRing R] {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) :
    (normSubSpmModule R (s / r) (div_nonneg hs hr.le)).toSpmModule ⟶
      SpmModule.internalHom (normSubSpmModule R r hr.le).toSModule
        (normSubSpmModule R s hs).toSpmModule :=
  SpmModule.homMk (normMulToInternalHom R hr hs)
    (fun k x ↦ SModule.hom_ext fun ℓ y ↦ Subtype.ext (funext fun p ↦ by
      let M₁ := normSubSpmModule R (s / r) (div_nonneg hs hr.le)
      let M₂ := normSubSpmModule R r hr.le; let M₃ := normSubSpmModule R s hs
      have h1 : ((((normMulToInternalHom R hr hs).app k (M₁.toSpmModule.neg.app k x) :
          M₂.toSModule ⟶ M₃.toSModule.shift k)).app ℓ y).val p =
          (-(x.val (finProdFinEquiv.symm p).1)) * y.val (finProdFinEquiv.symm p).2 := rfl
      have h2 : ((((SpmModule.internalHom M₂.toSModule M₃.toSpmModule).neg.app k
          ((normMulToInternalHom R hr hs).app k x) :
            M₂.toSModule ⟶ M₃.toSModule.shift k)).app ℓ y).val p =
          -(x.val (finProdFinEquiv.symm p).1 * y.val (finProdFinEquiv.symm p).2) := rfl
      rw [h1, h2]; exact neg_mul _ _))

/-- Underlying $\mathbb{S}$-module morphism of `normMulToInternalSpmHom` is
`normMulToInternalHom`. -/
@[simp, grind =] lemma normMulToInternalSpmHom_toHom (R : Type u) [SeminormedRing R] {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) :
    (normMulToInternalSpmHom R hr hs).toHom = normMulToInternalHom R hr hs := rfl

end NormSubmodules

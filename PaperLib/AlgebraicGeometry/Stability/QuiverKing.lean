module

public import Mathlib.Data.Int.Interval
public import PaperLib.AlgebraicGeometry.Stability.HarderNarasimhan
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Line
public import TauCeti.RepresentationTheory.Quiver.Representation.Subrepresentation

/-!
# King's $\theta$-Stability of Quiver Representations, Cocharacter Equivalence, and Wall-Crossing

This module develops King's $\theta$-stability for finite-dimensional quiver representations over a
field $k$, uniting the modular-lattice Harder–Narasimhan and Jordan–Hölder theory of
`PaperLib.AlgebraicGeometry.Stability.HarderNarasimhan` with integer cocharacter filtrations and
wall-crossing chambers on `TauCeti.Quiver.Kronecker A`.

## Main declarations

* `TauCeti.QuiverSubrep.instCompleteLattice`, `TauCeti.QuiverSubrep.instIsModularLattice`,
  `TauCeti.QuiverSubrep.map`, `TauCeti.QuiverSubrep.mapIso`, `TauCeti.QuiverSubrep.totalDim`.
* `TauCeti.kingPairing`, `TauCeti.IsKingSemistable`, `TauCeti.IsKingStable`,
  `TauCeti.normalizedKingWeight`, `TauCeti.QuiverCocharacterFiltration`,
  `TauCeti.QuiverCocharacterFiltration.cocharacterWeight`,
  `TauCeti.isKingSemistable_iff_cocharacterWeight_nonneg`,
  `TauCeti.isKingStable_iff_cocharacterWeight_pos`.
* `TauCeti.existsUnique_quiverHarderNarasimhanFiltration`,
  `TauCeti.quiverHarderNarasimhanFiltration`,
  `TauCeti.IsKingSemistable.exists_jordanHolder_compositionSeries`,
  `TauCeti.IsKingSemistable.exists_jordanHolder_ltSeries`,
  `TauCeti.quiver_compositionSeries_equivalent`.
* `TauCeti.kroneckerOneOneRep`, `TauCeti.kroneckerSinkSubrep`, `TauCeti.kroneckerPosWeight`,
  `TauCeti.kroneckerZeroWeight`, `TauCeti.kroneckerNegWeight`,
  `TauCeti.isKingSemistable_kroneckerPosWeight_iff_isKingStable`,
  `TauCeti.isKingStable_kroneckerPosWeight_kroneckerLineRep`,
  `TauCeti.isHarderNarasimhanFiltration_kroneckerNegWeight_iff`.

## References

* Davesh Maulik, Junliang Shen, *Cohomological $\chi$-independence for moduli of one-dimensional
  sheaves and moduli of Higgs bundles*, arXiv:2012.06627 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace TauCeti
open CategoryTheory

/-! ### 1. Complete Modular Lattice Structure and Isomorphism Transport on `QuiverSubrep` -/

namespace QuiverSubrep
section CompleteModularLattice
variable {k Q : Type*} [Field k] [Quiver Q] {M M' M'' : QuiverRep k Q}
/-- Vertexwise submodule sum of two quiver subrepresentations. -/
instance instMax : Max (QuiverSubrep M) where
  max N₁ N₂ :=
    { toSubmodule a := N₁.toSubmodule a ⊔ N₂.toSubmodule a
      map_mem {_ _} p {_} hx := by
        rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
        rw [map_add]; exact Submodule.add_mem_sup (N₁.map_mem p hy) (N₂.map_mem p hz) }

/-- Vertexwise submodule intersection of two quiver subrepresentations. -/
instance instMin : Min (QuiverSubrep M) where
  min N₁ N₂ :=
    { toSubmodule a := N₁.toSubmodule a ⊓ N₂.toSubmodule a
      map_mem {_ _} p {_} hx := ⟨N₁.map_mem p hx.1, N₂.map_mem p hx.2⟩ }

/-- Vertexwise supremum of a set of quiver subrepresentations. -/
instance instSupSet : SupSet (QuiverSubrep M) where
  sSup S :=
    { toSubmodule a := ⨆ N ∈ S, N.toSubmodule a
      map_mem {a b} p {_} hx :=
        (iSup₂_le fun N hN _ hy ↦ Submodule.mem_iSup_of_mem N
          (Submodule.mem_iSup_of_mem hN (N.map_mem p hy)) :
          ⨆ N ∈ S, N.toSubmodule a ≤ (⨆ N ∈ S, N.toSubmodule b).comap (M.map p).hom) hx }

/-- Vertexwise infimum of a set of quiver subrepresentations. -/
instance instInfSet : InfSet (QuiverSubrep M) where
  sInf S :=
    { toSubmodule a := ⨅ N ∈ S, N.toSubmodule a
      map_mem {_ _} p {_} hx := (Submodule.mem_iInf _).mpr fun N ↦
        (Submodule.mem_iInf _).mpr fun hN ↦
          N.map_mem p (((Submodule.mem_iInf _).mp (((Submodule.mem_iInf _).mp hx) N)) hN) }

/-- Complete lattice structure on `TauCeti.QuiverSubrep M` lifted from vertexwise submodules,
definitionally extending the existing `PartialOrder` and `BoundedOrder` instances. -/
instance instCompleteLattice : CompleteLattice (QuiverSubrep M) :=
  Function.Injective.completeLattice toSubmodule (fun _ _ h ↦ ext (congrFun h))
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ funext fun _ ↦ by simp only [iSup_apply]; rfl)
    (fun _ ↦ funext fun _ ↦ by simp only [iInf_apply]; rfl) rfl rfl

/-- Vertexwise submodule of a join of quiver subrepresentations. -/
@[simp, grind =] theorem toSubmodule_sup (N₁ N₂ : QuiverSubrep M) (a : Q) :
    (N₁ ⊔ N₂).toSubmodule a = N₁.toSubmodule a ⊔ N₂.toSubmodule a := rfl

/-- Vertexwise submodule of a meet of quiver subrepresentations. -/
@[simp, grind =] theorem toSubmodule_inf (N₁ N₂ : QuiverSubrep M) (a : Q) :
    (N₁ ⊓ N₂).toSubmodule a = N₁.toSubmodule a ⊓ N₂.toSubmodule a := rfl

/-- Vertexwise submodule of a set supremum of quiver subrepresentations. -/
@[simp, grind =] theorem toSubmodule_sSup (S : Set (QuiverSubrep M)) (a : Q) :
    (sSup S).toSubmodule a = ⨆ N ∈ S, N.toSubmodule a := rfl

/-- Vertexwise submodule of a set infimum of quiver subrepresentations. -/
@[simp, grind =] theorem toSubmodule_sInf (S : Set (QuiverSubrep M)) (a : Q) :
    (sInf S).toSubmodule a = ⨅ N ∈ S, N.toSubmodule a := rfl

/-- Vertexwise submodule of an indexed supremum of quiver subrepresentations. -/
@[simp, grind =] theorem toSubmodule_iSup {ι : Sort*} (f : ι → QuiverSubrep M) (a : Q) :
    (⨆ i, f i).toSubmodule a = ⨆ i, (f i).toSubmodule a := by
  rw [iSup, toSubmodule_sSup, iSup_range]

/-- Vertexwise submodule of an indexed infimum of quiver subrepresentations. -/
@[simp, grind =] theorem toSubmodule_iInf {ι : Sort*} (f : ι → QuiverSubrep M) (a : Q) :
    (⨅ i, f i).toSubmodule a = ⨅ i, (f i).toSubmodule a := by
  rw [iInf, toSubmodule_sInf, iInf_range]

/-- Modular lattice structure on `TauCeti.QuiverSubrep M` transferred vertexwise from subspaces. -/
instance instIsModularLattice : IsModularLattice (QuiverSubrep M) where
  sup_inf_le_assoc_of_le {_} y {_} hxz :=
    le_def.mpr fun a ↦ sup_inf_le_assoc_of_le (y.toSubmodule a) (le_def.mp hxz a)

/-- Order-preserving pushforward of subrepresentations along a morphism `f : M ⟶ M'`. -/
def map (f : M ⟶ M') : QuiverSubrep M →o QuiverSubrep M' where
  toFun N :=
    { toSubmodule a := (N.toSubmodule a).map (f.app a).hom
      map_mem {a b} p {_} hx := by
        rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
        have hnat : (f.app b).hom (M.map p y) = M'.map p ((f.app a).hom y) :=
          congrArg (fun g : M.obj a ⟶ M'.obj b ↦ g.hom y) (f.naturality p)
        exact hnat ▸ Submodule.mem_map_of_mem (N.map_mem p hy) }
  monotone' _ _ h := le_def.mpr fun a ↦ Submodule.map_mono (le_def.mp h a)

/-- Vertexwise submodule of the pushforward `QuiverSubrep.map f N`. -/
@[simp, grind =] theorem toSubmodule_map (f : M ⟶ M') (N : QuiverSubrep M) (a : Q) :
    (map f N).toSubmodule a = (N.toSubmodule a).map (f.app a).hom := rfl

/-- Composing `QuiverSubrep.map` along `f ≫ g = 𝟙 M` recovers the original subrepresentation. -/
theorem map_map_eq_self {f : M ⟶ M'} {g : M' ⟶ M} (hfg : f ≫ g = 𝟙 M)
    (N : QuiverSubrep M) : map g (map f N) = N :=
  ext fun a ↦ Submodule.ext fun x ↦ by
    have ha := NatTrans.congr_app hfg a
    simp only [toSubmodule_map, Submodule.mem_map]
    refine ⟨?_, fun hx ↦ ⟨(f.app a).hom x, ⟨x, hx, rfl⟩,
      congrArg (fun u : M.obj a ⟶ M.obj a ↦ u.hom x) ha⟩⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
    exact ((congrArg (fun u : M.obj a ⟶ M.obj a ↦ u.hom z) ha).symm.trans hzx) ▸ hz

/-- Order isomorphism `QuiverSubrep M ≃o QuiverSubrep M'` induced by `e : M ≅ M'`. -/
def mapIso (e : M ≅ M') : QuiverSubrep M ≃o QuiverSubrep M' where
  toFun := map e.hom
  invFun := map e.inv
  left_inv := map_map_eq_self e.hom_inv_id
  right_inv := map_map_eq_self e.inv_hom_id
  map_rel_iff' := ⟨fun h ↦ le_def.mpr fun a x hx ↦ by
      rcases Submodule.mem_map.mp (le_def.mp h a (Submodule.mem_map_of_mem hx)) with ⟨y, hy, hyx⟩
      exact (e.app a).toLinearEquiv.injective hyx ▸ hy,
    fun h ↦ (map e.hom).monotone h⟩

/-- Vertexwise submodule of `QuiverSubrep.mapIso e N`. -/
@[simp, grind =] theorem toSubmodule_mapIso (e : M ≅ M') (N : QuiverSubrep M) (a : Q) :
    (mapIso e N).toSubmodule a = (N.toSubmodule a).map (e.hom.app a).hom := rfl

/-- `QuiverSubrep.mapIso` sends the identity isomorphism to the identity order isomorphism. -/
@[simp] theorem mapIso_refl : mapIso (Iso.refl M) = OrderIso.refl (QuiverSubrep M) :=
  OrderIso.ext <| funext fun _ ↦ ext fun _ ↦ Submodule.ext fun x ↦
    ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- `QuiverSubrep.mapIso` commutes with taking inverses. -/
@[simp] theorem mapIso_symm (e : M ≅ M') : (mapIso e).symm = mapIso e.symm :=
  OrderIso.ext <| funext fun _ ↦ ext fun _ ↦ rfl

/-- `QuiverSubrep.mapIso` sends composition of isomorphisms to `OrderIso.trans`. -/
@[simp] theorem mapIso_trans (e₁ : M ≅ M') (e₂ : M' ≅ M'') :
    mapIso (e₁ ≪≫ e₂) = (mapIso e₁).trans (mapIso e₂) :=
  OrderIso.ext <| funext fun N ↦ ext fun a ↦ Submodule.ext fun x ↦ by
    simp only [toSubmodule_mapIso, OrderIso.trans_apply, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨(e₁.hom.app a).hom y, ⟨y, hy, rfl⟩, hxy⟩,
      fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ ⟨y, hy, hxy⟩⟩

private theorem finrank_mapIso_toSubmodule (e : M ≅ M') (N : QuiverSubrep M) (a : Q) :
    Module.finrank k ((mapIso e N).toSubmodule a) = Module.finrank k (N.toSubmodule a) := by
  have heq : (mapIso e N).toSubmodule a =
      (N.toSubmodule a).map (e.app a).toLinearEquiv.toLinearMap := Submodule.ext fun _ ↦ Iff.rfl
  exact (congrArg (fun W : Submodule k (M'.obj a) ↦ Module.finrank k W) heq).trans
    (LinearEquiv.finrank_map_eq (e.app a).toLinearEquiv (N.toSubmodule a))
end CompleteModularLattice
section TotalDim
variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q] {M M' : QuiverRep k Q}
/-- Total vector-space dimension `∑ a : Q, finrank k (N.toSubmodule a)` of a subrepresentation. -/
noncomputable def totalDim (N : QuiverSubrep M) : ℕ := ∑ a : Q, Module.finrank k (N.toSubmodule a)

/-- Definitional unfolding of `TauCeti.QuiverSubrep.totalDim`. -/
theorem totalDim_def (N : QuiverSubrep M) :
    N.totalDim = ∑ a : Q, Module.finrank k (N.toSubmodule a) := rfl

/-- The bottom quiver subrepresentation has total dimension `0`. -/
@[simp, grind =] theorem totalDim_bot : (⊥ : QuiverSubrep M).totalDim = 0 := by simp [totalDim_def]

/-- The total dimension of `⊤` is the sum of the dimension vector entries of `M`. -/
@[simp, grind =] theorem totalDim_top : (⊤ : QuiverSubrep M).totalDim = ∑ a : Q, dimVector M a :=
  Finset.sum_congr rfl fun a _ ↦ (finrank_top k (M.obj a)).trans (dimVector_apply M a).symm

/-- `QuiverSubrep.mapIso` preserves `totalDim`. -/
@[simp, grind =] theorem totalDim_mapIso (e : M ≅ M') (N : QuiverSubrep M) :
    (mapIso e N).totalDim = N.totalDim :=
  Finset.sum_congr rfl fun a _ ↦ finrank_mapIso_toSubmodule e N a

/-- Grassmann modular identity for `TauCeti.QuiverSubrep.totalDim`. -/
theorem totalDim_sup_add_totalDim_inf [∀ a : Q, FiniteDimensional k (M.obj a)]
    (N₁ N₂ : QuiverSubrep M) :
    (N₁ ⊔ N₂).totalDim + (N₁ ⊓ N₂).totalDim = N₁.totalDim + N₂.totalDim := by
  simp only [totalDim_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦
    Submodule.finrank_sup_add_finrank_inf_eq (N₁.toSubmodule a) (N₂.toSubmodule a)

/-- `TauCeti.QuiverSubrep.totalDim` is a modular rank on `QuiverSubrep M` when `Q` is finite and
`M` is pointwise finite-dimensional. -/
instance instIsModularRankTotalDim [∀ a : Q, FiniteDimensional k (M.obj a)] :
    Order.IsModularRank (totalDim (M := M)) where
  rk_bot := totalDim_bot
  strictMono N₁ N₂ hlt := by
    have hle := le_def.mp hlt.le
    have hnot : ¬ ∀ a : Q, N₂.toSubmodule a ≤ N₁.toSubmodule a := le_def.not.mp hlt.not_ge
    push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
    exact Finset.sum_lt_sum (fun a _ ↦ Submodule.finrank_mono (hle a))
      ⟨a₀, Finset.mem_univ a₀, Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (hle a₀) ha₀)⟩
  rk_sup_add_rk_inf := totalDim_sup_add_totalDim_inf
end TotalDim
end QuiverSubrep

/-! ### 2. King Pairing, Modular Degree, and King $\theta$-Stability -/

section KingPairingAndStability
variable {k Q G : Type*} [Field k] [Quiver Q] [Fintype Q] {M M' : QuiverRep k Q}
section Semiring
variable [Semiring G]
/-- King pairing `θ(N) = ∑ a : Q, θ a * finrank k (N.toSubmodule a)` of `θ` against `N`. -/
noncomputable def kingPairing (θ : Q → G) (N : QuiverSubrep M) : G :=
  ∑ a : Q, θ a * (Module.finrank k (N.toSubmodule a) : G)

/-- Definitional unfolding of `TauCeti.kingPairing`. -/
theorem kingPairing_def (θ : Q → G) (N : QuiverSubrep M) :
    kingPairing θ N = ∑ a : Q, θ a * (Module.finrank k (N.toSubmodule a) : G) := rfl

/-- The King pairing vanishes on the bottom subrepresentation `⊥`. -/
@[simp, grind =] theorem kingPairing_bot (θ : Q → G) : kingPairing θ (⊥ : QuiverSubrep M) = 0 := by
  simp [kingPairing_def]

/-- The zero weight pairs to `0` against every subrepresentation. -/
@[simp, grind =] theorem kingPairing_zero (N : QuiverSubrep M) :
    kingPairing (0 : Q → G) N = 0 := by simp [kingPairing_def]

/-- The King pairing on `⊤` pairs `θ` against the dimension vector of `M`. -/
theorem kingPairing_top (θ : Q → G) :
    kingPairing θ (⊤ : QuiverSubrep M) = ∑ a : Q, θ a * (dimVector M a : G) :=
  Finset.sum_congr rfl fun a _ ↦
    congrArg (fun d : ℕ ↦ θ a * (d : G))
      ((finrank_top k (M.obj a)).trans (dimVector_apply M a).symm)

/-- Additivity of `TauCeti.kingPairing` in the weight parameter `θ`. -/
theorem kingPairing_add (θ₁ θ₂ : Q → G) (N : QuiverSubrep M) :
    kingPairing (θ₁ + θ₂) N = kingPairing θ₁ N + kingPairing θ₂ N := by
  simp only [kingPairing_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `QuiverSubrep.mapIso` preserves `TauCeti.kingPairing`. -/
@[simp, grind =] theorem kingPairing_mapIso (e : M ≅ M') (θ : Q → G) (N : QuiverSubrep M) :
    kingPairing θ (QuiverSubrep.mapIso e N) = kingPairing θ N :=
  Finset.sum_congr rfl fun a _ ↦
    congrArg (fun d : ℕ ↦ θ a * (d : G)) (QuiverSubrep.finrank_mapIso_toSubmodule e N a)

/-- Grassmann modular valuation identity for `TauCeti.kingPairing`. -/
theorem kingPairing_sup_add_kingPairing_inf [∀ a : Q, FiniteDimensional k (M.obj a)]
    (θ : Q → G) (N₁ N₂ : QuiverSubrep M) :
    kingPairing θ (N₁ ⊔ N₂) + kingPairing θ (N₁ ⊓ N₂) = kingPairing θ N₁ + kingPairing θ N₂ := by
  simp only [kingPairing_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [QuiverSubrep.toSubmodule_sup, QuiverSubrep.toSubmodule_inf]
  simpa only [Nat.cast_add, mul_add] using congrArg (fun d : ℕ ↦ θ a * (d : G))
    (Submodule.finrank_sup_add_finrank_inf_eq (N₁.toSubmodule a) (N₂.toSubmodule a))

/-- `TauCeti.kingPairing θ` is a modular degree (`Order.IsModularDegree`) on `QuiverSubrep M`. -/
instance instIsModularDegreeKingPairing [∀ a : Q, FiniteDimensional k (M.obj a)] (θ : Q → G) :
    Order.IsModularDegree (kingPairing θ (M := M)) where
  deg_bot := kingPairing_bot θ
  deg_sup_add_deg_inf := kingPairing_sup_add_kingPairing_inf θ
end Semiring
section Ring
variable [Ring G]
/-- Negating the weight parameter negates `TauCeti.kingPairing`. -/
@[simp, grind =] theorem kingPairing_neg (θ : Q → G) (N : QuiverSubrep M) :
    kingPairing (-θ) N = -kingPairing θ N := by simp [kingPairing_def, Finset.sum_neg_distrib]

/-- Linearity of `TauCeti.kingPairing` under subtraction of weight parameters. -/
theorem kingPairing_sub (θ₁ θ₂ : Q → G) (N : QuiverSubrep M) :
    kingPairing (θ₁ - θ₂) N = kingPairing θ₁ N - kingPairing θ₂ N := by
  simp only [kingPairing_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
end Ring
section StabilityPredicates
variable [Semiring G] [Preorder G]
/-- King `θ`-semistability: `0 < totalDim ⊤`, `kingPairing θ ⊤ = 0`, and `kingPairing θ N ≤ 0` for
every subrepresentation `N : QuiverSubrep M`. -/
def IsKingSemistable (θ : Q → G) (M : QuiverRep k Q) : Prop :=
  0 < (⊤ : QuiverSubrep M).totalDim ∧
    kingPairing θ (⊤ : QuiverSubrep M) = 0 ∧ ∀ N : QuiverSubrep M, kingPairing θ N ≤ 0

/-- Definitional unfolding of `TauCeti.IsKingSemistable`. -/
theorem isKingSemistable_def (θ : Q → G) (M : QuiverRep k Q) :
    IsKingSemistable θ M = (0 < (⊤ : QuiverSubrep M).totalDim ∧
      kingPairing θ (⊤ : QuiverSubrep M) = 0 ∧ ∀ N : QuiverSubrep M, kingPairing θ N ≤ 0) := rfl

/-- Characterization of `TauCeti.IsKingSemistable` via positivity, vanishing, and bounds. -/
@[grind =] theorem isKingSemistable_iff {θ : Q → G} :
    IsKingSemistable θ M ↔ 0 < (⊤ : QuiverSubrep M).totalDim ∧
      kingPairing θ (⊤ : QuiverSubrep M) = 0 ∧ ∀ N : QuiverSubrep M, kingPairing θ N ≤ 0 := Iff.rfl

/-- King `θ`-stability: `θ`-semistability with `kingPairing θ N < 0` on `⊥ < N < ⊤`. -/
def IsKingStable (θ : Q → G) (M : QuiverRep k Q) : Prop :=
  IsKingSemistable θ M ∧ ∀ N : QuiverSubrep M, ⊥ < N → N < ⊤ → kingPairing θ N < 0

/-- Definitional unfolding of `TauCeti.IsKingStable`. -/
theorem isKingStable_def (θ : Q → G) (M : QuiverRep k Q) :
    IsKingStable θ M =
      (IsKingSemistable θ M ∧ ∀ N : QuiverSubrep M, ⊥ < N → N < ⊤ → kingPairing θ N < 0) := rfl

/-- Every King `θ`-stable representation is King `θ`-semistable. -/
theorem IsKingStable.isKingSemistable {θ : Q → G} (h : IsKingStable θ M) :
    IsKingSemistable θ M := h.1

/-- Isomorphism invariance of `TauCeti.IsKingSemistable` along `e : M ≅ M'`. -/
theorem isKingSemistable_congr (e : M ≅ M') (θ : Q → G) :
    IsKingSemistable θ M ↔ IsKingSemistable θ M' := by
  have htop : QuiverSubrep.mapIso e ⊤ = ⊤ := OrderIso.map_top (QuiverSubrep.mapIso e)
  have hd : (⊤ : QuiverSubrep M).totalDim = (⊤ : QuiverSubrep M').totalDim := by
    rw [← htop, QuiverSubrep.totalDim_mapIso]
  have hp : kingPairing θ (⊤ : QuiverSubrep M) = kingPairing θ (⊤ : QuiverSubrep M') := by
    rw [← htop, kingPairing_mapIso]
  rw [isKingSemistable_def, isKingSemistable_def, hd, hp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h N' ↦ ?_, fun h N ↦ ?_⟩
  · simpa only [kingPairing_mapIso] using h (QuiverSubrep.mapIso e.symm N')
  · simpa only [kingPairing_mapIso] using h (QuiverSubrep.mapIso e N)

/-- Isomorphism invariance of `TauCeti.IsKingStable` along `e : M ≅ M'`. -/
theorem isKingStable_congr (e : M ≅ M') (θ : Q → G) :
    IsKingStable θ M ↔ IsKingStable θ M' := by
  rw [isKingStable_def, isKingStable_def, isKingSemistable_congr e θ]
  refine and_congr_right fun _ ↦ ⟨fun h N' hb' ht' ↦ ?_, fun h N hb ht ↦ ?_⟩
  · simpa only [kingPairing_mapIso] using h (QuiverSubrep.mapIso e.symm N')
      (by simpa only [OrderIso.map_bot] using (QuiverSubrep.mapIso e.symm).lt_iff_lt.mpr hb')
      (by simpa only [OrderIso.map_top] using (QuiverSubrep.mapIso e.symm).lt_iff_lt.mpr ht')
  · simpa only [kingPairing_mapIso] using h (QuiverSubrep.mapIso e N)
      (by simpa only [OrderIso.map_bot] using (QuiverSubrep.mapIso e).lt_iff_lt.mpr hb)
      (by simpa only [OrderIso.map_top] using (QuiverSubrep.mapIso e).lt_iff_lt.mpr ht)
end StabilityPredicates
/-- Characterization of `TauCeti.IsKingStable` via strict negativity on proper subreps. -/
@[grind =] theorem isKingStable_iff [Semiring G] [PartialOrder G] {θ : Q → G} :
    IsKingStable θ M ↔ 0 < (⊤ : QuiverSubrep M).totalDim ∧ kingPairing θ (⊤ : QuiverSubrep M) = 0 ∧
      ∀ N : QuiverSubrep M, ⊥ < N → N < ⊤ → kingPairing θ N < 0 := by
  rw [isKingStable_def, isKingSemistable_def]
  refine ⟨fun ⟨⟨hd, htop, _⟩, hst⟩ ↦ ⟨hd, htop, hst⟩, fun ⟨hd, htop, hst⟩ ↦ ⟨⟨hd, htop, ?_⟩, hst⟩⟩
  intro N; rcases eq_or_lt_of_le (bot_le : ⊥ ≤ N) with rfl | hb; · simp
  rcases eq_or_lt_of_le (le_top : N ≤ ⊤) with rfl | ht; · exact htop.le
  exact (hst N hb ht).le
end KingPairingAndStability

/-! ### 3. Normalized Weight, Lattice Slope Equivalence, and Cocharacter Filtrations -/

section NormalizedWeightAndSlope
variable {k Q G : Type*} [Field k] [Quiver Q] [Fintype Q] {M : QuiverRep k Q}
/-- Normalized King weight `θ_{M, η}(a) = totalDim(⊤) * η(a) - kingPairing η ⊤`. -/
noncomputable def normalizedKingWeight [CommRing G] (M : QuiverRep k Q) (η : Q → G) (a : Q) : G :=
  ((⊤ : QuiverSubrep M).totalDim : G) * η a - kingPairing η (⊤ : QuiverSubrep M)

/-- Pointwise formula for `TauCeti.normalizedKingWeight`. -/
@[simp, grind =] theorem normalizedKingWeight_apply [CommRing G] (M : QuiverRep k Q)
    (η : Q → G) (a : Q) : normalizedKingWeight M η a =
      ((⊤ : QuiverSubrep M).totalDim : G) * η a - kingPairing η (⊤ : QuiverSubrep M) := rfl

/-- Evaluating `kingPairing` at `normalizedKingWeight M η` reproduces `Order.slopeDet`. -/
@[simp, grind =] theorem kingPairing_normalizedKingWeight [CommRing G] (M : QuiverRep k Q)
    (η : Q → G) (N : QuiverSubrep M) :
    kingPairing (normalizedKingWeight M η) N =
      Order.slopeDet QuiverSubrep.totalDim (kingPairing η) N (⊤ : QuiverSubrep M) := by
  simp only [kingPairing_def, normalizedKingWeight_apply, Order.slopeDet_def,
    QuiverSubrep.totalDim_def, Nat.cast_sum, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1; rw [mul_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The normalized weight `normalizedKingWeight M η` always pairs to `0` against `⊤`. -/
@[grind =] theorem kingPairing_normalizedKingWeight_top [CommRing G] (M : QuiverRep k Q)
    (η : Q → G) : kingPairing (normalizedKingWeight M η) (⊤ : QuiverSubrep M) = 0 := by
  rw [kingPairing_normalizedKingWeight, Order.slopeDet_self]

/-- Lattice slope-semistability of `(QuiverSubrep M, totalDim, kingPairing η)` is equivalent to
King `(normalizedKingWeight M η)`-semistability of `M`. -/
theorem isLatticeSemistable_iff_isKingSemistable_normalizedKingWeight
    [∀ a : Q, FiniteDimensional k (M.obj a)] [CommRing G] [PartialOrder G] (η : Q → G) :
    Order.IsLatticeSemistable QuiverSubrep.totalDim (kingPairing η (M := M)) ↔
      IsKingSemistable (normalizedKingWeight M η) M := by
  rw [Order.isLatticeSemistable_iff_slopeDet, isKingSemistable_iff,
    Order.IsModularRank.rk_pos_iff (rk := QuiverSubrep.totalDim (M := M)),
    kingPairing_normalizedKingWeight_top]
  simp only [true_and, kingPairing_normalizedKingWeight]

/-- Lattice slope-stability of `(QuiverSubrep M, totalDim, kingPairing η)` is equivalent to
King `(normalizedKingWeight M η)`-stability of `M`. -/
theorem isLatticeStable_iff_isKingStable_normalizedKingWeight
    [∀ a : Q, FiniteDimensional k (M.obj a)] [CommRing G] [PartialOrder G] (η : Q → G) :
    Order.IsLatticeStable QuiverSubrep.totalDim (kingPairing η (M := M)) ↔
      IsKingStable (normalizedKingWeight M η) M := by
  rw [Order.isLatticeStable_iff_slopeDet, isKingStable_iff,
    Order.IsModularRank.rk_pos_iff (rk := QuiverSubrep.totalDim (M := M)),
    kingPairing_normalizedKingWeight_top]
  simp only [true_and, kingPairing_normalizedKingWeight]

/-- When `kingPairing θ ⊤ = 0` in a linearly ordered commutative ring, King `θ`-semistability of `M`
coincides with `Order.IsLatticeSemistable QuiverSubrep.totalDim (kingPairing θ)`. -/
theorem isKingSemistable_iff_isLatticeSemistable [∀ a : Q, FiniteDimensional k (M.obj a)]
    [CommRing G] [LinearOrder G] [IsStrictOrderedRing G] {θ : Q → G}
    (hθ : kingPairing θ (⊤ : QuiverSubrep M) = 0) :
    IsKingSemistable θ M ↔
      Order.IsLatticeSemistable QuiverSubrep.totalDim (kingPairing θ (M := M)) := by
  rw [isKingSemistable_iff, Order.isLatticeSemistable_iff_slopeDet, hθ,
    Order.IsModularRank.rk_pos_iff (rk := QuiverSubrep.totalDim (M := M))]; simp only [true_and]
  refine and_congr_right fun hbt ↦ forall_congr' fun N ↦ ?_
  have hd : (0 : G) < (⊤ : QuiverSubrep M).totalDim :=
    Nat.cast_pos.mpr (Order.IsModularRank.rk_pos_iff.mpr hbt)
  rw [Order.slopeDet_def, hθ, zero_mul, sub_zero, mul_nonpos_iff]
  exact ⟨fun h ↦ Or.inr ⟨h, hd.le⟩, fun h ↦ h.elim (fun h1 ↦ absurd h1.2 hd.not_ge) And.left⟩

/-- When `kingPairing θ ⊤ = 0` in a linearly ordered commutative ring, King `θ`-stability of `M`
coincides with `Order.IsLatticeStable QuiverSubrep.totalDim (kingPairing θ)`. -/
theorem isKingStable_iff_isLatticeStable [∀ a : Q, FiniteDimensional k (M.obj a)]
    [CommRing G] [LinearOrder G] [IsStrictOrderedRing G] {θ : Q → G}
    (hθ : kingPairing θ (⊤ : QuiverSubrep M) = 0) :
    IsKingStable θ M ↔ Order.IsLatticeStable QuiverSubrep.totalDim (kingPairing θ (M := M)) := by
  rw [isKingStable_iff, Order.isLatticeStable_iff_slopeDet, hθ,
    Order.IsModularRank.rk_pos_iff (rk := QuiverSubrep.totalDim (M := M))]; simp only [true_and]
  refine and_congr_right fun hbt ↦ forall_congr' fun N ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hd : (0 : G) < (⊤ : QuiverSubrep M).totalDim :=
    Nat.cast_pos.mpr (Order.IsModularRank.rk_pos_iff.mpr hbt)
  rw [Order.slopeDet_def, hθ, zero_mul, sub_zero, mul_neg_iff]
  exact ⟨fun h ↦ Or.inr ⟨h, hd⟩, fun h ↦ h.elim (fun h1 ↦ absurd h1.2 hd.not_gt) And.left⟩

/-- Every King `θ`-semistable representation induces a slope-semistable subrep lattice. -/
theorem IsKingSemistable.isLatticeSemistable [∀ a : Q, FiniteDimensional k (M.obj a)]
    [CommRing G] [LinearOrder G] [IsStrictOrderedRing G] {θ : Q → G} (hss : IsKingSemistable θ M) :
    Order.IsLatticeSemistable QuiverSubrep.totalDim (kingPairing θ (M := M)) :=
  (isKingSemistable_iff_isLatticeSemistable hss.2.1).mp hss

/-- On a King `θ`-semistable representation, `Order.sameSlopeSet` is `{N | kingPairing θ N = 0}`. -/
theorem IsKingSemistable.mem_sameSlopeSet_iff [CommRing G] [LinearOrder G] [IsStrictOrderedRing G]
    {θ : Q → G} (hss : IsKingSemistable θ M) {N : QuiverSubrep M} :
    N ∈ Order.sameSlopeSet QuiverSubrep.totalDim (kingPairing θ) ↔ kingPairing θ N = 0 := by
  have hd : ((⊤ : QuiverSubrep M).totalDim : G) ≠ 0 := (Nat.cast_pos.mpr hss.1).ne'
  rw [Order.mem_sameSlopeSet, Order.slopeDet_def, hss.2.1, zero_mul, sub_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hd, Or.inl⟩
end NormalizedWeightAndSlope

/-! ### 4. Arrow-Compatible Cocharacter Filtrations and King's Cocharacter Criterion -/

/-- Arrow-compatible integer cocharacter filtration of `M`: an antitone `ℤ`-indexed filtration in
`QuiverSubrep M` that equals `⊤` for `t ≪ 0` and `⊥` for `t ≫ 0`. -/
@[ext]
structure QuiverCocharacterFiltration {k Q : Type*} [Field k] [Quiver Q] (M : QuiverRep k Q) where
  /-- The `t`-th subrepresentation step `F_t` of the filtration. -/
  step : ℤ → QuiverSubrep M
  /-- Decreasing filtration law `s ≤ t → step t ≤ step s`. -/
  antitone : Antitone step
  /-- Exhaustiveness: `step t = ⊤` for all sufficiently negative integers `t`. -/
  exists_eq_top : ∃ t_min : ℤ, ∀ t ≤ t_min, step t = ⊤
  /-- Separatedness: `step t = ⊥` for all sufficiently positive integers `t`. -/
  exists_eq_bot : ∃ t_max : ℤ, ∀ t > t_max, step t = ⊥
namespace QuiverCocharacterFiltration
section General
variable {k Q : Type*} [Field k] [Quiver Q] {M : QuiverRep k Q}
/-- A cocharacter filtration is *non-constant* if it attains some strictly intermediate step. -/
def IsNonconstant (F : QuiverCocharacterFiltration M) : Prop := ∃ t : ℤ, ⊥ < F.step t ∧ F.step t < ⊤

/-- Definitional unfolding of `QuiverCocharacterFiltration.IsNonconstant`. -/
theorem isNonconstant_def (F : QuiverCocharacterFiltration M) :
    F.IsNonconstant = ∃ t : ℤ, ⊥ < F.step t ∧ F.step t < ⊤ := rfl

/-- A cocharacter filtration is non-constant iff some step is strictly between `⊥` and `⊤`. -/
@[grind =] theorem isNonconstant_iff {F : QuiverCocharacterFiltration M} :
    F.IsNonconstant ↔ ∃ t : ℤ, ⊥ < F.step t ∧ F.step t < ⊤ := Iff.rfl

/-- Two-step cocharacter filtration equal to `⊤` for `t ≤ 0`, `N` at `1`, and `⊥` for `2 ≤ t`. -/
def twoStep (N : QuiverSubrep M) : QuiverCocharacterFiltration M where
  step t := if t ≤ 0 then ⊤ else if t = 1 then N else ⊥
  antitone _ _ _ := by
    dsimp only; split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  exists_eq_top := ⟨0, fun _ ht ↦ ite_eq_left ht⟩
  exists_eq_bot := ⟨1, fun t ht ↦ by simp [show ¬ t ≤ 0 by omega, show t ≠ 1 by omega]⟩

/-- Every non-positive step of `twoStep N` equals `⊤`. -/
theorem twoStep_step_of_nonpos (N : QuiverSubrep M) {t : ℤ} (ht : t ≤ 0) :
    (twoStep N).step t = ⊤ := ite_eq_left ht

/-- Step `0` of `twoStep N` equals `⊤`. -/
@[simp, grind =] theorem twoStep_step_zero (N : QuiverSubrep M) : (twoStep N).step 0 = ⊤ := rfl

/-- Step `1` of `twoStep N` equals `N`. -/
@[simp, grind =] theorem twoStep_step_one (N : QuiverSubrep M) : (twoStep N).step 1 = N := rfl

/-- Every step `t ≥ 2` of `twoStep N` equals `⊥`. -/
theorem twoStep_step_of_two_le (N : QuiverSubrep M) {t : ℤ} (ht : 2 ≤ t) :
    (twoStep N).step t = ⊥ := by
  change (if t ≤ 0 then ⊤ else if t = 1 then N else ⊥) = ⊥
  simp [show ¬ t ≤ 0 by omega, show t ≠ 1 by omega]

/-- `twoStep N` is non-constant iff `N` is strictly between `⊥` and `⊤`. -/
@[grind =] theorem isNonconstant_twoStep_iff {N : QuiverSubrep M} :
    (twoStep N).IsNonconstant ↔ ⊥ < N ∧ N < ⊤ := by
  refine ⟨fun ⟨t, hb, ht⟩ ↦ ?_, fun ⟨hb, ht⟩ ↦ ⟨1, hb, ht⟩⟩
  by_cases h0 : t ≤ 0; · rw [twoStep_step_of_nonpos N h0] at ht; exact (lt_irrefl _ ht).elim
  by_cases h2 : 2 ≤ t; · rw [twoStep_step_of_two_le N h2] at hb; exact (lt_irrefl _ hb).elim
  obtain rfl : t = 1 := by omega
  exact ⟨hb, ht⟩
end General
section CocharacterWeight
variable {k Q G : Type*} [Field k] [Quiver Q] [Fintype Q] [CommRing G] {M : QuiverRep k Q}
/-- Graded Hilbert–Mumford cocharacter pairing
`μ_θ(F) = - ∑ᶠ t : ℤ, t * ∑ a : Q, θ a * (finrank (F_t a) - finrank (F_{t+1} a))` against `-θ`. -/
noncomputable def cocharacterWeight (θ : Q → G) (F : QuiverCocharacterFiltration M) : G :=
  - ∑ᶠ t : ℤ, (t : G) * ∑ a : Q,
    θ a * ((Module.finrank k ((F.step t).toSubmodule a) : G) -
      (Module.finrank k ((F.step (t + 1)).toSubmodule a) : G))

/-- Definitional unfolding of `QuiverCocharacterFiltration.cocharacterWeight`. -/
theorem cocharacterWeight_def (θ : Q → G) (F : QuiverCocharacterFiltration M) :
    F.cocharacterWeight θ = - ∑ᶠ t : ℤ, (t : G) * ∑ a : Q,
      θ a * ((Module.finrank k ((F.step t).toSubmodule a) : G) -
        (Module.finrank k ((F.step (t + 1)).toSubmodule a) : G)) := rfl

private theorem summand_eq_kingPairing_sub (θ : Q → G) (F : QuiverCocharacterFiltration M)
    (t : ℤ) : (∑ a : Q, θ a * ((Module.finrank k ((F.step t).toSubmodule a) : G) -
        (Module.finrank k ((F.step (t + 1)).toSubmodule a) : G))) =
      kingPairing θ (F.step t) - kingPairing θ (F.step (t + 1)) := by
  simp only [kingPairing_def, mul_sub, Finset.sum_sub_distrib]

/-- Explicit finite-interval sum formula for `cocharacterWeight` whenever `F.step t = ⊤` for
`t ≤ t_min` and `F.step t = ⊥` for `t > t_max`. -/
theorem cocharacterWeight_eq_sum_Icc (θ : Q → G) (F : QuiverCocharacterFiltration M)
    {t_min t_max : ℤ} (htop : ∀ t ≤ t_min, F.step t = ⊤) (hbot : ∀ t > t_max, F.step t = ⊥) :
    F.cocharacterWeight θ = - ∑ t ∈ Finset.Icc t_min t_max, (t : G) * ∑ a : Q,
      θ a * ((Module.finrank k ((F.step t).toSubmodule a) : G) -
        (Module.finrank k ((F.step (t + 1)).toSubmodule a) : G)) := by
  rw [cocharacterWeight_def]; congr 1
  refine finsum_eq_sum_of_support_subset _ fun t ht ↦ ?_
  rw [Function.mem_support] at ht; by_contra hmem; rw [Finset.mem_coe, Finset.mem_Icc] at hmem
  have heq : F.step t = F.step (t + 1) := by
    by_cases hlt : t < t_min
    · exact (htop t hlt.le).trans (htop (t + 1) (by omega)).symm
    · exact (hbot t (by omega)).trans (hbot (t + 1) (by omega)).symm
  refine ht ?_; rw [summand_eq_kingPairing_sub, heq, sub_self, mul_zero]

/-- Reformulation of `cocharacterWeight` directly via differences of `kingPairing θ`. -/
theorem cocharacterWeight_eq_finsum_kingPairing (θ : Q → G) (F : QuiverCocharacterFiltration M) :
    F.cocharacterWeight θ =
      - ∑ᶠ t : ℤ, (t : G) * (kingPairing θ (F.step t) - kingPairing θ (F.step (t + 1))) := by
  rw [cocharacterWeight_def]; congr 1; exact finsum_congr fun t ↦ by rw [summand_eq_kingPairing_sub]

private theorem sum_Icc_mul_sub (g : ℤ → G) {a b : ℤ} (hab : a ≤ b) :
    (∑ t ∈ Finset.Icc a b, (t : G) * (g t - g (t + 1))) =
      (a : G) * g a + (∑ t ∈ Finset.Icc (a + 1) b, g t) - (b : G) * g (b + 1) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty (by omega : ¬a + 1 ≤ a), Finset.sum_empty]; ring
  | succ n ih =>
    have h1 : Finset.Icc a (a + ↑(n + 1)) = insert (a + ↑n + 1) (Finset.Icc a (a + ↑n)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : Finset.Icc (a + 1) (a + ↑(n + 1)) =
        insert (a + ↑n + 1) (Finset.Icc (a + 1) (a + ↑n)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp), ih (by omega), h2, Finset.sum_insert (by simp),
      show a + ↑(n + 1) + 1 = a + ↑n + 1 + 1 by omega]; push_cast; ring

/-- Summation-by-parts identity `μ_θ(F) = - ∑_{t = t_min + 1}^{t_max} θ(F_t)` when `kingPairing θ ⊤`
vanishes and `t_min ≤ t_max`. -/
theorem cocharacterWeight_eq_neg_sum_Icc (θ : Q → G) (F : QuiverCocharacterFiltration M)
    {t_min t_max : ℤ} (hle : t_min ≤ t_max) (htop : ∀ t ≤ t_min, F.step t = ⊤)
    (hbot : ∀ t > t_max, F.step t = ⊥) (hθ : kingPairing θ (⊤ : QuiverSubrep M) = 0) :
    F.cocharacterWeight θ = - ∑ t ∈ Finset.Icc (t_min + 1) t_max, kingPairing θ (F.step t) := by
  rw [cocharacterWeight_eq_sum_Icc θ F htop hbot]; congr 1; simp_rw [summand_eq_kingPairing_sub]
  rw [sum_Icc_mul_sub (fun t ↦ kingPairing θ (F.step t)) hle, htop t_min le_rfl, hθ, mul_zero,
    zero_add, hbot (t_max + 1) (by omega), kingPairing_bot, mul_zero, sub_zero]

/-- The cocharacter weight of `twoStep N` equals `-kingPairing θ N`. -/
@[simp, grind =] theorem cocharacterWeight_twoStep (θ : Q → G) (N : QuiverSubrep M) :
    (twoStep N).cocharacterWeight θ = -kingPairing θ N := by
  rw [cocharacterWeight_eq_sum_Icc θ (twoStep N) (t_min := 0) (t_max := 1)
    (fun _ ht ↦ twoStep_step_of_nonpos N ht) (fun _ ht ↦ twoStep_step_of_two_le N (by omega))]
  simp_rw [summand_eq_kingPairing_sub]
  rw [sum_Icc_mul_sub (fun t ↦ kingPairing θ ((twoStep N).step t)) (by decide)]
  simp [twoStep_step_of_two_le N le_rfl]
end CocharacterWeight
end QuiverCocharacterFiltration
section KingCocharacterCriterion
variable {k Q G : Type*} [Field k] [Quiver Q] [Fintype Q] [CommRing G] [PartialOrder G]
  [IsOrderedAddMonoid G] {M : QuiverRep k Q} {θ : Q → G}
/-- **King's Cocharacter Criterion (Semistable Case)**: assuming `0 < totalDim ⊤` and
`kingPairing θ ⊤ = 0`, `M` is King `θ`-semistable iff `0 ≤ F.cocharacterWeight θ` for all `F`. -/
theorem isKingSemistable_iff_cocharacterWeight_nonneg
    (hd : 0 < (⊤ : QuiverSubrep M).totalDim) (hθ : kingPairing θ (⊤ : QuiverSubrep M) = 0) :
    IsKingSemistable θ M ↔ ∀ F : QuiverCocharacterFiltration M, 0 ≤ F.cocharacterWeight θ := by
  refine ⟨fun hss F ↦ ?_, fun hF ↦ ⟨hd, hθ, fun N ↦ ?_⟩⟩
  · obtain ⟨t_min, htop⟩ := F.exists_eq_top; obtain ⟨t_max, hbot⟩ := F.exists_eq_bot
    rw [F.cocharacterWeight_eq_neg_sum_Icc θ (le_max_left t_min t_max) htop
      (fun t ht ↦ hbot t ((le_max_right t_min t_max).trans_lt ht)) hθ, ← Finset.sum_neg_distrib]
    exact Finset.sum_nonneg fun t _ ↦ neg_nonneg.mpr (hss.2.2 (F.step t))
  · simpa only [QuiverCocharacterFiltration.cocharacterWeight_twoStep, neg_nonneg] using
      hF (QuiverCocharacterFiltration.twoStep N)

/-- **King's Cocharacter Criterion (Stable Case)**: assuming `0 < totalDim ⊤` and
`kingPairing θ ⊤ = 0`, `M` is King `θ`-stable iff `0 < F.cocharacterWeight θ` for every
non-constant cocharacter filtration `F`. -/
theorem isKingStable_iff_cocharacterWeight_pos
    (hd : 0 < (⊤ : QuiverSubrep M).totalDim) (hθ : kingPairing θ (⊤ : QuiverSubrep M) = 0) :
    IsKingStable θ M ↔
      ∀ F : QuiverCocharacterFiltration M, F.IsNonconstant → 0 < F.cocharacterWeight θ := by
  rw [isKingStable_iff]
  refine ⟨fun ⟨_, _, hst⟩ F ⟨t₀, hb₀, ht₀⟩ ↦ ?_, fun hF ↦ ⟨hd, hθ, fun N hb ht ↦ ?_⟩⟩
  · have hss : IsKingSemistable θ M := (isKingStable_iff.mpr ⟨hd, hθ, hst⟩).isKingSemistable
    obtain ⟨t_min, htop⟩ := F.exists_eq_top; obtain ⟨t_max, hbot⟩ := F.exists_eq_bot
    let b : ℤ := max t_min t_max
    have hb_bot : ∀ t > b, F.step t = ⊥ :=
      fun t ht ↦ hbot t ((le_max_right t_min t_max).trans_lt ht)
    have ht₀_mem : t₀ ∈ Finset.Icc (t_min + 1) b := Finset.mem_Icc.mpr
      ⟨by by_contra hle; rw [htop t₀ (by omega)] at ht₀; exact lt_irrefl _ ht₀,
        by by_contra hgt; rw [hb_bot t₀ (by omega)] at hb₀; exact lt_irrefl _ hb₀⟩
    rw [F.cocharacterWeight_eq_neg_sum_Icc θ (le_max_left t_min t_max) htop hb_bot hθ,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_pos' (fun t _ ↦ neg_nonneg.mpr (hss.2.2 (F.step t)))
      ⟨t₀, ht₀_mem, neg_pos.mpr (hst (F.step t₀) hb₀ ht₀)⟩
  · simpa only [QuiverCocharacterFiltration.cocharacterWeight_twoStep, neg_pos] using
      hF (QuiverCocharacterFiltration.twoStep N)
        (QuiverCocharacterFiltration.isNonconstant_twoStep_iff.mpr ⟨hb, ht⟩)
end KingCocharacterCriterion

/-! ### 5. Harder–Narasimhan and Jordan–Hölder Filtrations of Quiver Representations -/

section HarderNarasimhanAndJordanHolder
variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
/-- Uniform upper bound `kingPairing η N ≤ ∑ a : Q, |η a| * dimVector M a` on `QuiverSubrep M`. -/
theorem kingPairing_le_sum_abs_mul_dimVector {M : QuiverRep k Q}
    [∀ a : Q, FiniteDimensional k (M.obj a)] (η : Q → ℤ) (N : QuiverSubrep M) :
    kingPairing η N ≤ ∑ a : Q, |η a| * (dimVector M a : ℤ) := by
  rw [kingPairing_def]; refine Finset.sum_le_sum fun a _ ↦ ?_
  have hle : Module.finrank k (N.toSubmodule a) ≤ dimVector M a :=
    (Submodule.finrank_le (N.toSubmodule a)).trans_eq (dimVector_apply M a).symm
  exact (mul_le_mul_of_nonneg_right (le_abs_self (η a)) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (abs_nonneg (η a)))

/-- **Harder–Narasimhan Existence and Uniqueness for Quiver Representations**: for any `η : Q → ℤ`,
every pointwise finite-dimensional `M` admits a unique Harder–Narasimhan filtration. -/
theorem existsUnique_quiverHarderNarasimhanFiltration (M : QuiverRep k Q)
    [∀ a : Q, FiniteDimensional k (M.obj a)] (η : Q → ℤ) :
    ∃! f : LTSeries (QuiverSubrep M),
      Order.IsHarderNarasimhanFiltration QuiverSubrep.totalDim (kingPairing η) f :=
  Order.existsUnique_isHarderNarasimhanFiltration_int_of_bddAbove fun _ _ _ ↦
    ⟨∑ a : Q, |η a| * (dimVector M a : ℤ),
      fun _ ⟨N, _, hd⟩ ↦ hd ▸ kingPairing_le_sum_abs_mul_dimVector η N⟩

/-- Canonical Harder–Narasimhan filtration of `M` for an integer weight `η : Q → ℤ`. -/
noncomputable def quiverHarderNarasimhanFiltration (M : QuiverRep k Q)
    [∀ a : Q, FiniteDimensional k (M.obj a)] (η : Q → ℤ) : LTSeries (QuiverSubrep M) :=
  (existsUnique_quiverHarderNarasimhanFiltration M η).choose

/-- Defining specification of `TauCeti.quiverHarderNarasimhanFiltration`. -/
theorem quiverHarderNarasimhanFiltration_spec (M : QuiverRep k Q)
    [∀ a : Q, FiniteDimensional k (M.obj a)] (η : Q → ℤ) :
    Order.IsHarderNarasimhanFiltration QuiverSubrep.totalDim (kingPairing η)
      (quiverHarderNarasimhanFiltration M η) :=
  (existsUnique_quiverHarderNarasimhanFiltration M η).choose_spec.1

/-- Uniqueness characterization of `TauCeti.quiverHarderNarasimhanFiltration`. -/
theorem eq_quiverHarderNarasimhanFiltration {M : QuiverRep k Q}
    [∀ a : Q, FiniteDimensional k (M.obj a)] {η : Q → ℤ} {f : LTSeries (QuiverSubrep M)}
    (hf : Order.IsHarderNarasimhanFiltration QuiverSubrep.totalDim (kingPairing η) f) :
    f = quiverHarderNarasimhanFiltration M η :=
  (existsUnique_quiverHarderNarasimhanFiltration M η).choose_spec.2 f hf
section JordanHolder
variable {G : Type*} [CommRing G] [LinearOrder G] [IsStrictOrderedRing G]
  {M : QuiverRep k Q} [∀ a : Q, FiniteDimensional k (M.obj a)] {θ : Q → G}
/-- Typeclass bridge endowing `Order.sameSlopeSublattice` with `JordanHolderLattice` when `M` is
King `θ`-semistable. -/
instance instFactIsLatticeSemistableOfIsKingSemistable [Fact (IsKingSemistable θ M)] :
    Fact (Order.IsLatticeSemistable QuiverSubrep.totalDim (kingPairing θ (M := M))) :=
  ⟨(Fact.out : IsKingSemistable θ M).isLatticeSemistable⟩

/-- **Jordan–Hölder Composition Series Existence**: under `[Fact (IsKingSemistable θ M)]`, `M`
admits a composition series in `Order.sameSlopeSublattice` with `θ(N_j) = 0` and slope-stable
successive intervals. -/
theorem IsKingSemistable.exists_jordanHolder_compositionSeries [Fact (IsKingSemistable θ M)] :
    ∃ s : CompositionSeries
        (Order.sameSlopeSublattice QuiverSubrep.totalDim (kingPairing θ (M := M))),
      s.head = ⊥ ∧ s.last = ⊤ ∧ (∀ j : Fin (s.length + 1), kingPairing θ (s j).val = 0) ∧
        ∀ i : Fin s.length,
          Order.IsIntervalStable QuiverSubrep.totalDim (kingPairing θ)
            (s i.castSucc).val (s i.succ).val := by
  have hss : IsKingSemistable θ M := Fact.out
  obtain ⟨s, hbot, htop, hst⟩ := Order.exists_compositionSeries_sameSlopeSublattice
    (rk := QuiverSubrep.totalDim (M := M)) (deg := kingPairing θ)
  exact ⟨s, hbot, htop, fun j ↦ hss.mem_sameSlopeSet_iff.mp (s j).property, hst⟩

/-- Ambient `LTSeries (QuiverSubrep M)` form of Jordan–Hölder filtration existence for any King
`θ`-semistable representation `M`. -/
theorem IsKingSemistable.exists_jordanHolder_ltSeries (hss : IsKingSemistable θ M) :
    ∃ f : LTSeries (QuiverSubrep M),
      f.head = ⊥ ∧ f.last = ⊤ ∧ (∀ j : Fin (f.length + 1), kingPairing θ (f j) = 0) ∧
        ∀ i : Fin f.length,
          Order.IsIntervalStable QuiverSubrep.totalDim (kingPairing θ)
            (f i.castSucc) (f i.succ) := by
  have : Fact (IsKingSemistable θ M) := ⟨hss⟩
  obtain ⟨s, hbot, htop, hzero, hst⟩ :=
    IsKingSemistable.exists_jordanHolder_compositionSeries (M := M) (θ := θ)
  exact ⟨⟨s.length, fun j ↦ (s j).val, fun i ↦ (s.step i).lt⟩,
    congrArg Subtype.val hbot, congrArg Subtype.val htop, hzero, hst⟩

/-- **Jordan–Hölder S-Equivalence for King `θ`-Semistable Quiver Representations**: any two
composition series from `⊥` to `⊤` in the zero-pairing sublattice are Jordan–Hölder equivalent. -/
theorem quiver_compositionSeries_equivalent [Fact (IsKingSemistable θ M)]
    (s₁ s₂ : CompositionSeries
      (Order.sameSlopeSublattice QuiverSubrep.totalDim (kingPairing θ (M := M))))
    (h₁_bot : s₁.head = ⊥) (h₁_top : s₁.last = ⊤)
    (h₂_bot : s₂.head = ⊥) (h₂_top : s₂.last = ⊤) : s₁.Equivalent s₂ :=
  Order.compositionSeries_sameSlopeSublattice_equivalent s₁ s₂ h₁_bot h₁_top h₂_bot h₂_top
end JordanHolder
end HarderNarasimhanAndJordanHolder

/-! ### 6. Wall-Crossing Chambers for $(1, 1)$-Kronecker Representations -/

section KroneckerWallCrossing
universe u v
variable {k : Type u} [Field k] {A : Type v}
variable (k) in
/-- The $(1, 1)$-representation `M_f` of `Quiver.Kronecker A` placing `k` at both vertices with
arrow `a : A` acting by scalar multiplication `f a`. -/
def kroneckerOneOneRep (f : A → k) : QuiverRep k (Quiver.Kronecker A) :=
  kroneckerRep k (ModuleCat.of k k) (ModuleCat.of k k)
    fun a ↦ ModuleCat.ofHom (LinearMap.mulLeft k (f a))

/-- Definitional unfolding of `TauCeti.kroneckerOneOneRep`. -/
theorem kroneckerOneOneRep_def (f : A → k) :
    kroneckerOneOneRep k f = kroneckerRep k (ModuleCat.of k k) (ModuleCat.of k k)
      (fun a ↦ ModuleCat.ofHom (LinearMap.mulLeft k (f a))) := rfl

/-- The source vertex space of `kroneckerOneOneRep k f` is `ModuleCat.of k k`. -/
@[simp] theorem kroneckerOneOneRep_obj_src (f : A → k) :
    (kroneckerOneOneRep k f).obj (Quiver.Kronecker.src : Paths (Quiver.Kronecker A)) =
      ModuleCat.of k k := kroneckerRep_obj_src _ _ _

/-- The target vertex space of `kroneckerOneOneRep k f` is `ModuleCat.of k k`. -/
@[simp] theorem kroneckerOneOneRep_obj_tgt (f : A → k) :
    (kroneckerOneOneRep k f).obj (Quiver.Kronecker.tgt : Paths (Quiver.Kronecker A)) =
      ModuleCat.of k k := kroneckerRep_obj_tgt _ _ _

/-- Arrow `a` acts on `kroneckerOneOneRep k f` by left multiplication by `f a`. -/
theorem kroneckerOneOneRep_map_arrowPath (f : A → k) (a : A) :
    (kroneckerOneOneRep k f).map (Quiver.Kronecker.arrowPath a) =
      ModuleCat.ofHom (LinearMap.mulLeft k (f a)) := kroneckerRep_map_arrowPath _ _ _ a

/-- Pointwise action of arrow `a` on `kroneckerOneOneRep k f` is multiplication by `f a`. -/
@[simp] theorem kroneckerOneOneRep_map_arrowPath_apply (f : A → k) (a : A) (x : k) :
    ((kroneckerOneOneRep k f).map (Quiver.Kronecker.arrowPath a)).hom x = f a * x :=
  congrArg (fun g : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ g.hom x)
    (kroneckerOneOneRep_map_arrowPath f a)

/-- Every vertex space of `TauCeti.kroneckerOneOneRep k f` is finite-dimensional (`k` itself). -/
instance instFiniteDimensionalKroneckerOneOneRep (f : A → k) (w : Quiver.Kronecker A) :
    FiniteDimensional k ((kroneckerOneOneRep k f).obj w) := by
  cases w <;> exact inferInstanceAs (FiniteDimensional k k)

private theorem finrank_kroneckerOneOneRep_obj (f : A → k) (w : Quiver.Kronecker A) :
    Module.finrank k ((kroneckerOneOneRep k f).obj w) = 1 := by
  cases w <;> exact Module.finrank_self k

/-- The dimension vector of `TauCeti.kroneckerOneOneRep k f` equals `1` at both vertices. -/
theorem dimVector_kroneckerOneOneRep (f : A → k) (w : Quiver.Kronecker A) :
    dimVector (kroneckerOneOneRep k f) w = 1 :=
  (dimVector_apply _ w).trans (finrank_kroneckerOneOneRep_obj f w)

/-- The total dimension of `kroneckerOneOneRep k f` is `2`. -/
theorem totalDim_top_kroneckerOneOneRep (f : A → k) :
    (⊤ : QuiverSubrep (kroneckerOneOneRep k f)).totalDim = 2 := by
  rw [QuiverSubrep.totalDim_top, Quiver.Kronecker.sum_univ, dimVector_kroneckerOneOneRep,
    dimVector_kroneckerOneOneRep]

variable (k) in
/-- The sink subrepresentation `S_tgt = (0, k)` of `TauCeti.kroneckerOneOneRep k f`. -/
def kroneckerSinkSubrep (f : A → k) : QuiverSubrep (kroneckerOneOneRep k f) where
  toSubmodule | .src => ⊥ | .tgt => ⊤
  map_mem {u w} p {_} hx := by
    cases u <;> cases w
    · rw [(Submodule.mem_bot k).mp hx, map_zero]; exact zero_mem _
    · exact Submodule.mem_top
    · exact isEmptyElim p
    · exact Submodule.mem_top

/-- At `.src`, `kroneckerSinkSubrep k f` is the zero submodule `⊥`. -/
@[simp, grind =] theorem kroneckerSinkSubrep_toSubmodule_src (f : A → k) :
    (kroneckerSinkSubrep k f).toSubmodule .src = ⊥ := rfl

/-- At `.tgt`, `kroneckerSinkSubrep k f` is the full submodule `⊤`. -/
@[simp, grind =] theorem kroneckerSinkSubrep_toSubmodule_tgt (f : A → k) :
    (kroneckerSinkSubrep k f).toSubmodule .tgt = ⊤ := rfl

/-- The total dimension of `kroneckerSinkSubrep k f` is `1`. -/
@[simp, grind =] theorem totalDim_kroneckerSinkSubrep (f : A → k) :
    (kroneckerSinkSubrep k f).totalDim = 1 := by
  rw [QuiverSubrep.totalDim_def, Quiver.Kronecker.sum_univ, kroneckerSinkSubrep_toSubmodule_src,
    kroneckerSinkSubrep_toSubmodule_tgt, finrank_bot, finrank_top, zero_add]
  exact finrank_kroneckerOneOneRep_obj f .tgt

/-- The sink subrepresentation `kroneckerSinkSubrep k f` is strictly above `⊥`. -/
theorem bot_lt_kroneckerSinkSubrep (f : A → k) :
    (⊥ : QuiverSubrep (kroneckerOneOneRep k f)) < kroneckerSinkSubrep k f :=
  (Order.IsModularRank.rk_pos_iff (rk := QuiverSubrep.totalDim)).mp (by simp)

/-- The sink subrepresentation `kroneckerSinkSubrep k f` is strictly below `⊤`. -/
theorem kroneckerSinkSubrep_lt_top (f : A → k) :
    kroneckerSinkSubrep k f < (⊤ : QuiverSubrep (kroneckerOneOneRep k f)) :=
  (Order.IsModularRank.rk_lt_rk_iff_of_le (rk := QuiverSubrep.totalDim) le_top).mp
    (by rw [totalDim_kroneckerSinkSubrep, totalDim_top_kroneckerOneOneRep]; decide)

private def kroneckerSourceSubrepOfZero {f : A → k} (hf : ∀ a : A, f a = 0) :
    QuiverSubrep (kroneckerOneOneRep k f) where
  toSubmodule | .src => ⊤ | .tgt => ⊥
  map_mem {u w} p {x} hx := by
    cases u <;> cases w
    · exact Submodule.mem_top
    · obtain ⟨a, rfl⟩ := Quiver.Kronecker.arrowPath_surjective p
      have hhom : (kroneckerOneOneRep k f).map (Quiver.Kronecker.arrowPath a) = 0 := by
        rw [kroneckerOneOneRep_map_arrowPath, hf a]
        exact ModuleCat.hom_ext (LinearMap.ext fun y : k ↦ zero_mul y)
      have happ : (kroneckerOneOneRep k f).map (Quiver.Kronecker.arrowPath a) x = 0 :=
        congrArg (fun g : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ g.hom x) hhom
      exact happ ▸ zero_mem _
    · exact isEmptyElim p
    · rw [(Submodule.mem_bot k).mp hx, map_zero]; exact zero_mem _

private theorem submodule_self_eq_bot_or_top (W : Submodule k (ModuleCat.of k k)) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : ∃ x ∈ W, x ≠ (0 : k)
  · obtain ⟨x, hxW, hx0⟩ := h; refine Or.inr (Submodule.eq_top_iff'.mpr fun y ↦ ?_)
    have hy : (y * x⁻¹) • x = y := by
      change (y * x⁻¹) * x = y; rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    exact hy ▸ W.smul_mem (y * x⁻¹) hxW
  · push Not at h; exact Or.inl ((Submodule.eq_bot_iff W).mpr h)

private theorem eq_sink_or_forall_zero_of_proper {f : A → k}
    {N : QuiverSubrep (kroneckerOneOneRep k f)} (hb : ⊥ < N) (ht : N < ⊤) :
    N = kroneckerSinkSubrep k f ∨
      ((∀ a : A, f a = 0) ∧ N.toSubmodule .src = ⊤ ∧ N.toSubmodule .tgt = ⊥) := by
  rcases submodule_self_eq_bot_or_top (N.toSubmodule .src) with hsrc | hsrc <;>
    rcases submodule_self_eq_bot_or_top (N.toSubmodule .tgt) with htgt | htgt
  · exact absurd (QuiverSubrep.ext fun w ↦ by cases w <;> assumption) hb.ne'
  · exact Or.inl (QuiverSubrep.ext fun w ↦ by cases w <;> assumption)
  · refine Or.inr ⟨fun a ↦ ?_, hsrc, htgt⟩
    let x1 : (kroneckerOneOneRep k f).obj .src := (1 : k)
    have h1 : x1 ∈ N.toSubmodule .src := by rw [hsrc]; trivial
    have hbot : (kroneckerOneOneRep k f).map (Quiver.Kronecker.arrowPath a) x1 ∈
        (⊥ : Submodule k (ModuleCat.of k k)) := htgt ▸ N.map_mem (Quiver.Kronecker.arrowPath a) h1
    have hzero : ((kroneckerOneOneRep k f).map (Quiver.Kronecker.arrowPath a)).hom (1 : k) = 0 :=
      (Submodule.mem_bot k).mp hbot
    exact ((kroneckerOneOneRep_map_arrowPath_apply f a 1).trans (mul_one (f a))).symm.trans hzero
  · exact absurd (QuiverSubrep.ext fun w ↦ by cases w <;> assumption) ht.ne

/-- Positive-chamber King weight `θ_+ = (+1, -1)` on `TauCeti.Quiver.Kronecker A`. -/
def kroneckerPosWeight : Quiver.Kronecker A → ℤ | .src => 1 | .tgt => -1

/-- Value of `kroneckerPosWeight` at `.src` is `1`. -/
@[simp, grind =]
theorem kroneckerPosWeight_src : kroneckerPosWeight (.src : Quiver.Kronecker A) = 1 := rfl

/-- Value of `kroneckerPosWeight` at `.tgt` is `-1`. -/
@[simp, grind =]
theorem kroneckerPosWeight_tgt : kroneckerPosWeight (.tgt : Quiver.Kronecker A) = -1 := rfl

/-- Wall King weight `θ_0 = (0, 0)` on `TauCeti.Quiver.Kronecker A`. -/
def kroneckerZeroWeight : Quiver.Kronecker A → ℤ := 0

/-- Evaluation of `kroneckerZeroWeight` is identically `0`. -/
@[simp, grind =]
theorem kroneckerZeroWeight_apply (w : Quiver.Kronecker A) : kroneckerZeroWeight w = 0 := rfl

/-- Negative-chamber King weight `θ_- = (-1, +1)` on `TauCeti.Quiver.Kronecker A`. -/
def kroneckerNegWeight : Quiver.Kronecker A → ℤ | .src => -1 | .tgt => 1

/-- Value of `kroneckerNegWeight` at `.src` is `-1`. -/
@[simp, grind =]
theorem kroneckerNegWeight_src : kroneckerNegWeight (.src : Quiver.Kronecker A) = -1 := rfl

/-- Value of `kroneckerNegWeight` at `.tgt` is `1`. -/
@[simp, grind =]
theorem kroneckerNegWeight_tgt : kroneckerNegWeight (.tgt : Quiver.Kronecker A) = 1 := rfl

/-- The positive-chamber weight `θ_+` pairs to `0` against `⊤`. -/
@[simp, grind =] theorem kingPairing_kroneckerPosWeight_top (f : A → k) :
    kingPairing kroneckerPosWeight (⊤ : QuiverSubrep (kroneckerOneOneRep k f)) = 0 := by
  rw [kingPairing_top, Quiver.Kronecker.sum_univ, dimVector_kroneckerOneOneRep,
    dimVector_kroneckerOneOneRep]; simp

/-- On the positive chamber `θ_+`, `kroneckerSinkSubrep k f` has King pairing `-1`. -/
@[simp, grind =] theorem kingPairing_kroneckerPosWeight_sinkSubrep (f : A → k) :
    kingPairing kroneckerPosWeight (kroneckerSinkSubrep k f) = -1 := by
  rw [kingPairing_def, Quiver.Kronecker.sum_univ, kroneckerSinkSubrep_toSubmodule_src,
    kroneckerSinkSubrep_toSubmodule_tgt, finrank_bot, finrank_top,
    finrank_kroneckerOneOneRep_obj f .tgt]; norm_num

private theorem kingPairing_kroneckerPosWeight_sourceOfZero {f : A → k} (hf : ∀ a : A, f a = 0) :
    kingPairing kroneckerPosWeight (kroneckerSourceSubrepOfZero (k := k) hf) = 1 := by
  have hsrc : (kroneckerSourceSubrepOfZero (k := k) hf).toSubmodule .src = ⊤ := rfl
  have htgt : (kroneckerSourceSubrepOfZero (k := k) hf).toSubmodule .tgt = ⊥ := rfl
  rw [kingPairing_def, Quiver.Kronecker.sum_univ, hsrc, htgt, finrank_top, finrank_bot,
    finrank_kroneckerOneOneRep_obj f .src]; norm_num

/-- **Positive Chamber (`θ_+ = (+1, -1)`) Stability**: `kroneckerOneOneRep k f` is King `θ_+`-stable
if and only if at least one arrow scalar `f a` is nonzero. -/
theorem isKingStable_kroneckerPosWeight_iff (f : A → k) :
    IsKingStable kroneckerPosWeight (kroneckerOneOneRep k f) ↔ ∃ a : A, f a ≠ 0 := by
  have hd : 0 < (⊤ : QuiverSubrep (kroneckerOneOneRep k f)).totalDim := by
    rw [totalDim_top_kroneckerOneOneRep]; decide
  refine ⟨fun hst ↦ ?_, fun ⟨a, ha⟩ ↦ isKingStable_iff.mpr ⟨hd, by simp, fun N hb ht ↦ ?_⟩⟩
  · by_contra hall; push Not at hall
    have hle := hst.isKingSemistable.2.2 (kroneckerSourceSubrepOfZero (k := k) hall)
    rw [kingPairing_kroneckerPosWeight_sourceOfZero hall] at hle; omega
  · rcases eq_sink_or_forall_zero_of_proper hb ht with rfl | ⟨hall, _, _⟩
    · simp
    · exact absurd (hall a) ha

/-- **Positive Chamber (`θ_+ = (+1, -1)`) Semistability**: `kroneckerOneOneRep k f` is King
`θ_+`-semistable if and only if at least one arrow scalar `f a` is nonzero. -/
theorem isKingSemistable_kroneckerPosWeight_iff (f : A → k) :
    IsKingSemistable kroneckerPosWeight (kroneckerOneOneRep k f) ↔ ∃ a : A, f a ≠ 0 := by
  refine ⟨fun hss ↦ ?_,
    fun hex ↦ ((isKingStable_kroneckerPosWeight_iff f).mpr hex).isKingSemistable⟩
  by_contra hall; push Not at hall
  have hle := hss.2.2 (kroneckerSourceSubrepOfZero (k := k) hall)
  rw [kingPairing_kroneckerPosWeight_sourceOfZero hall] at hle; omega

/-- **Positive Chamber Semistable-Stable Coincidence**: on `(1, 1)`-representations of
`Quiver.Kronecker A`, King `θ_+`-semistability and King `θ_+`-stability are equivalent. -/
theorem isKingSemistable_kroneckerPosWeight_iff_isKingStable (f : A → k) :
    IsKingSemistable kroneckerPosWeight (kroneckerOneOneRep k f) ↔
      IsKingStable kroneckerPosWeight (kroneckerOneOneRep k f) :=
  (isKingSemistable_kroneckerPosWeight_iff f).trans (isKingStable_kroneckerPosWeight_iff f).symm

/-- Canonical isomorphism between `TauCeti.kroneckerLineRep` and `TauCeti.kroneckerOneOneRep`. -/
noncomputable def kroneckerLineRepIsoOneOne (a₁ : A) (c : k) :
    kroneckerLineRep k a₁ c ≅
      kroneckerOneOneRep k (fun a ↦ by classical exact if a = a₁ then c else 1) :=
  kroneckerIso (Iso.refl _) (Iso.refl _) fun a ↦ by
    classical
    refine (Category.comp_id _).trans ((Category.id_comp _).symm.trans ?_)
    rw [kroneckerOneOneRep_map_arrowPath]
    by_cases ha : a = a₁
    · subst ha; rw [kroneckerLineRep_map_arrowPath_self, ite_eq_left rfl]; rfl
    · rw [kroneckerLineRep_map_arrowPath_of_ne ha, ite_eq_right ha]
      exact ModuleCat.hom_ext (LinearMap.ext fun x : k ↦ (one_mul x).symm)

/-- Sharp King `θ_+`-stability criterion for `TauCeti.kroneckerLineRep k a₁ c`. -/
theorem isKingStable_kroneckerPosWeight_kroneckerLineRep_iff (a₁ : A) (c : k) :
    IsKingStable kroneckerPosWeight (kroneckerLineRep k a₁ c) ↔ c ≠ 0 ∨ ∃ b : A, b ≠ a₁ := by
  classical
  rw [isKingStable_congr (kroneckerLineRepIsoOneOne a₁ c) kroneckerPosWeight,
    isKingStable_kroneckerPosWeight_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, ?_⟩
  · by_cases hba : b = a₁
    · subst hba; exact Or.inl (by simpa using hb)
    · exact Or.inr ⟨b, hba⟩
  · rintro (hc | ⟨b, hb⟩); exacts [⟨a₁, by simp [hc]⟩, ⟨b, by simp [hb]⟩]

/-- When `[Nontrivial A]`, every `TauCeti.kroneckerLineRep k a₁ c` is King `θ_+`-stable. -/
theorem isKingStable_kroneckerPosWeight_kroneckerLineRep [Nontrivial A] (a₁ : A) (c : k) :
    IsKingStable kroneckerPosWeight (kroneckerLineRep k a₁ c) :=
  (isKingStable_kroneckerPosWeight_kroneckerLineRep_iff a₁ c).mpr (Or.inr (exists_ne a₁))

/-- **Wall (`θ_0 = (0, 0)`) Semistability**: every `kroneckerOneOneRep k f` is `θ_0`-semistable. -/
theorem isKingSemistable_kroneckerZeroWeight (f : A → k) :
    IsKingSemistable kroneckerZeroWeight (kroneckerOneOneRep k f) :=
  ⟨by rw [totalDim_top_kroneckerOneOneRep]; decide, kingPairing_zero _,
    fun N ↦ (kingPairing_zero N).le⟩

/-- **Wall (`θ_0 = (0, 0)`) Instability**: no `kroneckerOneOneRep k f` is King `θ_0`-stable. -/
theorem not_isKingStable_kroneckerZeroWeight (f : A → k) :
    ¬ IsKingStable kroneckerZeroWeight (kroneckerOneOneRep k f) := fun hst ↦ by
  have hlt := hst.2 (kroneckerSinkSubrep k f)
    (bot_lt_kroneckerSinkSubrep f) (kroneckerSinkSubrep_lt_top f)
  simp [kroneckerZeroWeight] at hlt

/-- On the negative chamber `θ_- = (-1, +1)`, `kroneckerSinkSubrep k f` has King pairing `+1`. -/
@[simp, grind =] theorem kingPairing_kroneckerNegWeight_sinkSubrep (f : A → k) :
    kingPairing kroneckerNegWeight (kroneckerSinkSubrep k f) = 1 := by
  rw [kingPairing_def, Quiver.Kronecker.sum_univ, kroneckerSinkSubrep_toSubmodule_src,
    kroneckerSinkSubrep_toSubmodule_tgt, finrank_bot, finrank_top,
    finrank_kroneckerOneOneRep_obj f .tgt]; norm_num

/-- The negative-chamber weight `θ_-` pairs to `0` against `⊤`. -/
@[simp, grind =] theorem kingPairing_kroneckerNegWeight_top (f : A → k) :
    kingPairing kroneckerNegWeight (⊤ : QuiverSubrep (kroneckerOneOneRep k f)) = 0 := by
  rw [kingPairing_top, Quiver.Kronecker.sum_univ, dimVector_kroneckerOneOneRep,
    dimVector_kroneckerOneOneRep]; simp

/-- **Negative Chamber (`θ_- = (-1, +1)`) Instability**: no `kroneckerOneOneRep k f` is King
`θ_-`-semistable. -/
theorem not_isKingSemistable_kroneckerNegWeight (f : A → k) :
    ¬ IsKingSemistable kroneckerNegWeight (kroneckerOneOneRep k f) := fun hss ↦ by
  have hle := hss.2.2 (kroneckerSinkSubrep k f)
  rw [kingPairing_kroneckerNegWeight_sinkSubrep] at hle; omega

variable (k) in
/-- The two-step filtration `⊥ < kroneckerSinkSubrep k f < ⊤` of `kroneckerOneOneRep k f`. -/
def kroneckerNegChamberHNFiltration (f : A → k) :
    LTSeries (QuiverSubrep (kroneckerOneOneRep k f)) :=
  ⟨2, ![⊥, kroneckerSinkSubrep k f, ⊤], fun i ↦ by
    fin_cases i; exacts [bot_lt_kroneckerSinkSubrep f, kroneckerSinkSubrep_lt_top f]⟩

/-- The chain `⊥ < kroneckerSinkSubrep k f < ⊤` is a Harder–Narasimhan filtration of
`kroneckerOneOneRep k f` for `θ_- = (-1, +1)`. -/
theorem isHarderNarasimhanFiltration_kroneckerNegChamber (f : A → k) :
    Order.IsHarderNarasimhanFiltration QuiverSubrep.totalDim (kingPairing kroneckerNegWeight)
      (kroneckerNegChamberHNFiltration k f) := by
  have hcov₁ : (⊥ : QuiverSubrep (kroneckerOneOneRep k f)) ⋖ kroneckerSinkSubrep k f :=
    ⟨bot_lt_kroneckerSinkSubrep f, fun z hz₁ hz₂ ↦ by
      have h1 := Order.IsModularRank.strictMono (rk := QuiverSubrep.totalDim) hz₁
      have h2 := Order.IsModularRank.strictMono (rk := QuiverSubrep.totalDim) hz₂
      simp only [QuiverSubrep.totalDim_bot, totalDim_kroneckerSinkSubrep] at h1 h2; omega⟩
  have hcov₂ : kroneckerSinkSubrep k f ⋖ (⊤ : QuiverSubrep (kroneckerOneOneRep k f)) :=
    ⟨kroneckerSinkSubrep_lt_top f, fun z hz₁ hz₂ ↦ by
      have h1 := Order.IsModularRank.strictMono (rk := QuiverSubrep.totalDim) hz₁
      have h2 := Order.IsModularRank.strictMono (rk := QuiverSubrep.totalDim) hz₂
      simp only [totalDim_kroneckerSinkSubrep, totalDim_top_kroneckerOneOneRep] at h1 h2; omega⟩
  refine ⟨rfl, rfl, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact (Order.CovBy.isIntervalStable _ _ hcov₁).isIntervalSemistable
    · exact (Order.CovBy.isIntervalStable _ _ hcov₂).isIntervalSemistable
  · fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · change 0 < Order.relSlopeDet QuiverSubrep.totalDim (kingPairing kroneckerNegWeight)
        ⊥ (kroneckerSinkSubrep k f) (kroneckerSinkSubrep k f) ⊤
      rw [Order.relSlopeDet_def, kingPairing_bot, kingPairing_kroneckerNegWeight_sinkSubrep,
        kingPairing_kroneckerNegWeight_top, QuiverSubrep.totalDim_bot,
        totalDim_kroneckerSinkSubrep, totalDim_top_kroneckerOneOneRep]; norm_num
    · exact absurd (Fin.lt_def.mp hij) (by norm_num)
    · exact (lt_irrefl _ hij).elim

/-- **Negative Chamber Unique Harder–Narasimhan Filtration**: `![⊥, kroneckerSinkSubrep k f, ⊤]` is
the unique Harder–Narasimhan filtration of `(QuiverSubrep M_f, totalDim, kingPairing θ_-)`. -/
theorem isHarderNarasimhanFiltration_kroneckerNegWeight_iff (f : A → k)
    (g : LTSeries (QuiverSubrep (kroneckerOneOneRep k f))) :
    Order.IsHarderNarasimhanFiltration QuiverSubrep.totalDim (kingPairing kroneckerNegWeight) g ↔
      g = kroneckerNegChamberHNFiltration k f :=
  ⟨fun hg ↦ hg.unique (isHarderNarasimhanFiltration_kroneckerNegChamber f),
    fun hg ↦ hg ▸ isHarderNarasimhanFiltration_kroneckerNegChamber f⟩

/-- On the negative chamber, the HN filtration equals `kroneckerNegChamberHNFiltration`. -/
@[simp] theorem quiverHarderNarasimhanFiltration_kroneckerNegWeight (f : A → k) :
    quiverHarderNarasimhanFiltration (kroneckerOneOneRep k f) kroneckerNegWeight =
      kroneckerNegChamberHNFiltration k f :=
  (eq_quiverHarderNarasimhanFiltration (isHarderNarasimhanFiltration_kroneckerNegChamber f)).symm
end KroneckerWallCrossing

/-! ### 7. Authentic `[Nontrivial]` Witnesses on the Rational Kronecker Quiver -/

section Witnesses
/-- Authentic `[Nontrivial]` positive and negative witnesses over `ℚ` on `Quiver.Kronecker (Fin 2)`
for `TauCeti.IsKingStable`, `TauCeti.IsKingSemistable`, and `QuiverCocharacterFiltration`. -/
theorem exists_kronecker_rat_king_witnesses :
    Nontrivial (Quiver.Kronecker (Fin 2)) ∧
      Nontrivial (QuiverSubrep (kroneckerOneOneRep ℚ (fun _ : Fin 2 ↦ (1 : ℚ)))) ∧
      (∃ (θ : Quiver.Kronecker (Fin 2) → ℤ)
          (M : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2))), IsKingStable θ M) ∧
      (∃ (θ : Quiver.Kronecker (Fin 2) → ℤ)
          (M : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2))),
        IsKingSemistable θ M ∧ ¬ IsKingStable θ M) ∧
      (∃ (θ : Quiver.Kronecker (Fin 2) → ℤ)
          (M : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2))),
        0 < (⊤ : QuiverSubrep M).totalDim ∧ kingPairing θ (⊤ : QuiverSubrep M) = 0 ∧
          ¬ IsKingSemistable θ M) ∧
      (∃ F₁ F₂ : QuiverCocharacterFiltration (kroneckerOneOneRep ℚ (fun _ : Fin 2 ↦ (1 : ℚ))),
        F₁.IsNonconstant ∧ ¬ F₂.IsNonconstant) := by
  let f1 : Fin 2 → ℚ := fun _ ↦ 1
  let M1 : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2)) := kroneckerOneOneRep ℚ f1
  have hbt : (⊥ : QuiverSubrep M1) < ⊤ :=
    (bot_lt_kroneckerSinkSubrep f1).trans (kroneckerSinkSubrep_lt_top f1)
  have hd : 0 < (⊤ : QuiverSubrep M1).totalDim := by
    rw [totalDim_top_kroneckerOneOneRep]; decide
  exact ⟨⟨⟨.src, .tgt, Quiver.Kronecker.src_ne_tgt⟩⟩, ⟨⟨⊥, ⊤, hbt.ne⟩⟩,
    ⟨kroneckerPosWeight, kroneckerLineRep ℚ (0 : Fin 2) (1 : ℚ),
      isKingStable_kroneckerPosWeight_kroneckerLineRep (0 : Fin 2) (1 : ℚ)⟩,
    ⟨kroneckerZeroWeight, M1, isKingSemistable_kroneckerZeroWeight f1,
      not_isKingStable_kroneckerZeroWeight f1⟩,
    ⟨kroneckerNegWeight, M1, hd, kingPairing_kroneckerNegWeight_top f1,
      not_isKingSemistable_kroneckerNegWeight f1⟩,
    ⟨QuiverCocharacterFiltration.twoStep (kroneckerSinkSubrep ℚ f1),
      QuiverCocharacterFiltration.twoStep ⊥,
      QuiverCocharacterFiltration.isNonconstant_twoStep_iff.mpr
        ⟨bot_lt_kroneckerSinkSubrep f1, kroneckerSinkSubrep_lt_top f1⟩,
      fun h ↦ lt_irrefl _ (QuiverCocharacterFiltration.isNonconstant_twoStep_iff.mp h).1⟩⟩
end Witnesses
end TauCeti

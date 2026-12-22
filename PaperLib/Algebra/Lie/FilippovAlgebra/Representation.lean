module

public import PaperLib.Algebra.Lie.FilippovAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Kasymov Representations, Fundamental Multiplication, and Semi-Direct Products

Theory of the fundamental left Leibniz multiplication on `⋀[R]^(n - 1) L`, Kasymov representations
`Algebra.FilippovRepresentation R n L V`, and Kasymov semi-direct product Filippov algebras
`Algebra.FilippovSemidirect ρ`, proved under standard Lean axioms.

## Main declarations
- `Algebra.FilippovAlgebra.removeNth`, `Algebra.FilippovAlgebra.removeNth_succ`
- `Algebra.FilippovAlgebra.fundamentalMul`, `Algebra.FilippovAlgebra.fundamentalMul_apply_ιMulti`,
  `Algebra.FilippovAlgebra.fundamentalMul_ιMulti_ιMulti`,
  `Algebra.FilippovAlgebra.adExterior_fundamentalMul`,
  `Algebra.FilippovAlgebra.fundamentalMul_leibniz`, `Algebra.FundamentalLeibniz`,
  `Algebra.FundamentalLeibniz.instLeftLeibnizRing`,
  `Algebra.FundamentalLeibniz.instLeftLeibnizAlgebra`, `Algebra.FundamentalLeibniz.adLeibnizHom`
- `Algebra.FilippovRepresentation`, `Algebra.FilippovRepresentation.exteriorAct`,
  `Algebra.FilippovRepresentation.exteriorAct_commutator`,
  `Algebra.FilippovRepresentation.exteriorActLeibnizHom`,
  `Algebra.FilippovRepresentation.ofSnoc`, `Algebra.FilippovRepresentation.ofLastSlot`,
  `Algebra.FilippovRepresentation.zero`, `Algebra.FilippovRepresentation.adjoint`
- `Algebra.FilippovAlgebra.semidirectBracket`,
  `Algebra.FilippovAlgebra.semidirectBracket_apply`,
  `Algebra.FilippovAlgebra.semidirectBracket_filippov_iff`, `Algebra.FilippovSemidirect`,
  `Algebra.FilippovSemidirect.instFilippovAlgebra`, `Algebra.FilippovSemidirect.inl`,
  `Algebra.FilippovSemidirect.fstHom`

## References

* Shuai Hou, Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*, arXiv:2108.04407
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Algebra

/-! ### 1. Omitted-Slot Tuple Helper and Fundamental Leibniz Multiplication -/

namespace FilippovAlgebra

/-- Delete slot `i` from `u : Fin n → α`, returning `Fin (n - 1) → α` without requiring
`n = m + 1` at the type level (`0 < n` is witnessed by `i : Fin n`). -/
@[expose]
def removeNth {n : ℕ} {α : Type*} (i : Fin n) (u : Fin n → α) : Fin (n - 1) → α :=
  (Fin.cast (Nat.sub_add_cancel i.pos).symm i).removeNth
    (u ∘ Fin.cast (Nat.sub_add_cancel i.pos))

/-- Definitional unfolding of `FilippovAlgebra.removeNth`. -/
theorem removeNth_def {n : ℕ} {α : Type*} (i : Fin n) (u : Fin n → α) :
    removeNth i u = (Fin.cast (Nat.sub_add_cancel i.pos).symm i).removeNth
      (u ∘ Fin.cast (Nat.sub_add_cancel i.pos)) := rfl

@[simp, grind =]
theorem removeNth_succ {m : ℕ} {α : Type*} (i : Fin (m + 1)) (u : Fin (m + 1) → α) :
    removeNth i u = i.removeNth u := rfl

/-- Compatibility between `FilippovAlgebra.snocRemoveNth` and `FilippovAlgebra.removeNth`. -/
theorem snocRemoveNth_eq_snoc_removeNth {n : ℕ} {α : Type*} (i : Fin n) (u : Fin n → α) (v : α) :
    snocRemoveNth i u v =
      Fin.snoc (removeNth i u) v ∘ Fin.cast (Nat.sub_add_cancel i.pos).symm := rfl

section FundamentalMul
variable (R : Type*) (n : ℕ) (L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R n L]

/-- Fundamental left Leibniz multiplication `X ∘ Y := δ_{n-1}(ad(X))(Y)` on `⋀[R]^(n - 1) L`. -/
noncomputable def fundamentalMul :
    ⋀[R]^(n - 1) L →ₗ[R] ⋀[R]^(n - 1) L →ₗ[R] ⋀[R]^(n - 1) L :=
  LinearMap.mk₂ R
    (fun X Y ↦ exteriorPower.lieMap (n - 1) (adExterior R n L X) Y)
    (fun X₁ X₂ Y ↦ by simp [map_add])
    (fun c X Y ↦ by simp [map_smul])
    (fun X Y₁ Y₂ ↦ by simp [map_add])
    (fun c X Y ↦ by simp [map_smul])

/-- `fundamentalMul R n L X` agrees with `exteriorPower.lieMap (n - 1) (adExterior R n L X)`. -/
theorem fundamentalMul_eq_lieMap (X : ⋀[R]^(n - 1) L) :
    fundamentalMul R n L X = exteriorPower.lieMap (n - 1) (adExterior R n L X) := by
  ext Y; rfl

@[simp, grind =]
theorem fundamentalMul_apply_ιMulti (X : ⋀[R]^(n - 1) L) (y : Fin (n - 1) → L) :
    fundamentalMul R n L X (exteriorPower.ιMulti R (n - 1) y) =
      ∑ i : Fin (n - 1),
        exteriorPower.ιMulti R (n - 1) (Function.update y i (adExterior R n L X (y i))) := by
  rw [fundamentalMul_eq_lieMap, exteriorPower.lieMap_apply_ιMulti]

/-- Formula for `fundamentalMul` on two pure exterior powers `ιMulti x` and `ιMulti y`. -/
@[grind =]
theorem fundamentalMul_ιMulti_ιMulti (x y : Fin (n - 1) → L) :
    fundamentalMul R n L (exteriorPower.ιMulti R (n - 1) x) (exteriorPower.ιMulti R (n - 1) y) =
      ∑ i : Fin (n - 1),
        exteriorPower.ιMulti R (n - 1) (Function.update y i (adAlternating R n L x (y i))) := by
  simp only [fundamentalMul_apply_ιMulti, adExterior_ιMulti]

/-- Formula for `fundamentalMul` on pure exterior powers at arity `m + 1`. -/
@[grind =]
theorem fundamentalMul_succ_ιMulti_ιMulti {m : ℕ} {L' : Type*} [AddCommGroup L'] [Module R L']
    [FilippovAlgebra R (m + 1) L'] (x y : Fin m → L') :
    fundamentalMul R (m + 1) L' (exteriorPower.ιMulti R m x) (exteriorPower.ιMulti R m y) =
      ∑ i : Fin m,
        exteriorPower.ιMulti R m (Function.update y i (bracket R (Fin.snoc x (y i)))) := by
  change fundamentalMul R (m + 1) L' (exteriorPower.ιMulti R (m + 1 - 1) x)
      (exteriorPower.ιMulti R (m + 1 - 1) y) = _
  rw [fundamentalMul_ιMulti_ιMulti]
  rfl

/-- `adExterior` intertwines `fundamentalMul` with the endomorphism commutator on `L`. -/
theorem adExterior_fundamentalMul (X Y : ⋀[R]^(n - 1) L) :
    adExterior R n L (fundamentalMul R n L X Y) =
      adExterior R n L X ∘ₗ adExterior R n L Y - adExterior R n L Y ∘ₗ adExterior R n L X := by
  rw [fundamentalMul_eq_lieMap]
  exact (adExterior_commutator_eq R n L X Y).symm

/-- Lie-bracket form of `FilippovAlgebra.adExterior_fundamentalMul`. -/
theorem adExterior_fundamentalMul_eq_lie (X Y : ⋀[R]^(n - 1) L) :
    adExterior R n L (fundamentalMul R n L X Y) = ⁅adExterior R n L X, adExterior R n L Y⁆ := by
  rw [adExterior_fundamentalMul]
  ext z; simp [Ring.lie_def]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Left Leibniz identity `X ∘ (Y ∘ Z) = (X ∘ Y) ∘ Z + Y ∘ (X ∘ Z)` on `⋀[R]^(n - 1) L`. -/
theorem fundamentalMul_leibniz (X Y Z : ⋀[R]^(n - 1) L) :
    fundamentalMul R n L X (fundamentalMul R n L Y Z) =
      fundamentalMul R n L (fundamentalMul R n L X Y) Z +
        fundamentalMul R n L Y (fundamentalMul R n L X Z) := by
  apply sub_eq_iff_eq_add.mp
  simp only [fundamentalMul_eq_lieMap]
  let φ := exteriorPower.lieMap (K := R) (V := L) (n - 1)
  have hlie :
      φ (adExterior R n L X) ∘ₗ φ (adExterior R n L Y) -
        φ (adExterior R n L Y) ∘ₗ φ (adExterior R n L X) =
      ⁅φ (adExterior R n L X), φ (adExterior R n L Y)⁆ := by
    ext w; simp
  have hmap : ⁅φ (adExterior R n L X), φ (adExterior R n L Y)⁆ =
      φ ⁅adExterior R n L X, adExterior R n L Y⁆ :=
    (φ.map_lie' (x := adExterior R n L X) (y := adExterior R n L Y)).symm
  change (φ (adExterior R n L X) ∘ₗ φ (adExterior R n L Y) -
    φ (adExterior R n L Y) ∘ₗ φ (adExterior R n L X)) Z =
      φ (adExterior R n L (φ (adExterior R n L X) Y)) Z
  rw [hlie, hmap, ← adExterior_fundamentalMul_eq_lie, fundamentalMul_eq_lieMap]

end FundamentalMul
end FilippovAlgebra

/-- Nominal wrapper equipping the fundamental object `⋀[R]^(n - 1) L` of a Filippov algebra
with its canonical `LeftLeibnizRing` and `LeftLeibnizAlgebra R` structures given by
`FilippovAlgebra.fundamentalMul`. -/
structure FundamentalLeibniz (R : Type*) (n : ℕ) (L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] where
  /-- Wrap an exterior `(n - 1)`-tensor in `FundamentalLeibniz R n L`. -/
  ofExterior ::
  /-- Underlying exterior `(n - 1)`-tensor in `⋀[R]^(n - 1) L`. -/
  val : ⋀[R]^(n - 1) L

namespace FundamentalLeibniz
section Basic
variable {R : Type*} {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

@[ext]
theorem ext {X Y : FundamentalLeibniz R n L} (h : X.val = Y.val) : X = Y := by
  cases X; cases Y; exact congrArg _ h

/-- Additive commutative group structure on `FundamentalLeibniz R n L`. -/
instance : AddCommGroup (FundamentalLeibniz R n L) :=
  { add := fun X Y ↦ ⟨X.val + Y.val⟩, zero := ⟨0⟩, neg := fun X ↦ ⟨-X.val⟩,
    sub := fun X Y ↦ ⟨X.val - Y.val⟩, nsmul := fun k X ↦ ⟨k • X.val⟩,
    zsmul := fun k X ↦ ⟨k • X.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- `R`-module structure on `FundamentalLeibniz R n L`. -/
instance : Module R (FundamentalLeibniz R n L) :=
  { smul := fun c X ↦ ⟨c • X.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

@[simp] theorem val_zero : (0 : FundamentalLeibniz R n L).val = 0 := rfl

@[simp] theorem val_add (X Y : FundamentalLeibniz R n L) : (X + Y).val = X.val + Y.val := rfl

@[simp] theorem val_neg (X : FundamentalLeibniz R n L) : (-X).val = -X.val := rfl

@[simp] theorem val_sub (X Y : FundamentalLeibniz R n L) : (X - Y).val = X.val - Y.val := rfl

@[simp] theorem val_smul (c : R) (X : FundamentalLeibniz R n L) :
    (c • X).val = c • X.val := rfl

variable (R n L) in
/-- Canonical `R`-linear equivalence identifying `⋀[R]^(n - 1) L` with
`FundamentalLeibniz R n L`. -/
noncomputable def linearEquiv : ⋀[R]^(n - 1) L ≃ₗ[R] FundamentalLeibniz R n L :=
  { toFun := ofExterior, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem linearEquiv_apply (X : ⋀[R]^(n - 1) L) :
    linearEquiv R n L X = ⟨X⟩ := by rfl

@[simp] theorem linearEquiv_symm_apply (X : FundamentalLeibniz R n L) :
    (linearEquiv R n L).symm X = X.val := by rfl

variable [FilippovAlgebra R n L]

/-- Left Leibniz bracket `⁅X, Y⁆ := ⟨FilippovAlgebra.fundamentalMul R n L X.val Y.val⟩` on
`FundamentalLeibniz R n L`. -/
noncomputable instance instBracket :
    Bracket (FundamentalLeibniz R n L) (FundamentalLeibniz R n L) :=
  ⟨fun X Y ↦ ⟨FilippovAlgebra.fundamentalMul R n L X.val Y.val⟩⟩

/-- Definitional unfolding of the bracket on `FundamentalLeibniz R n L`. -/
theorem lie_def (X Y : FundamentalLeibniz R n L) :
    ⁅X, Y⁆ = ⟨FilippovAlgebra.fundamentalMul R n L X.val Y.val⟩ := by rfl

@[simp, grind =]
theorem val_lie (X Y : FundamentalLeibniz R n L) :
    ⁅X, Y⁆.val = FilippovAlgebra.fundamentalMul R n L X.val Y.val := by rfl

/-- `LeftLeibnizRing` instance on `FundamentalLeibniz R n L`. -/
noncomputable instance instLeftLeibnizRing : LeftLeibnizRing (FundamentalLeibniz R n L) where
  add_lie X₁ X₂ Y := ext <| by simp [map_add]
  lie_add X Y₁ Y₂ := ext <| by simp [map_add]
  leibniz_lie X Y Z := ext <| by
    simpa only [val_lie, val_add] using
      FilippovAlgebra.fundamentalMul_leibniz R n L X.val Y.val Z.val

/-- `LeftLeibnizAlgebra R` instance on `FundamentalLeibniz R n L`. -/
noncomputable instance instLeftLeibnizAlgebra :
    LeftLeibnizAlgebra R (FundamentalLeibniz R n L) where
  smul_lie c X Y := ext <| by simp [map_smul]
  lie_smul c X Y := ext <| by simp [map_smul]

attribute [local instance 100] LieRing.ofAssociativeRing in
variable (R n L) in
/-- The adjoint action `adExterior R n L` bundled as a `LeibnizHom` from
`FundamentalLeibniz R n L` into `Module.End R L`. -/
noncomputable def adLeibnizHom :
    LeibnizHom R (FundamentalLeibniz R n L) (Module.End R L) where
  toLinearMap := FilippovAlgebra.adExterior R n L ∘ₗ (linearEquiv R n L).symm.toLinearMap
  map_lie' {X Y} := by
    change FilippovAlgebra.adExterior R n L (FilippovAlgebra.fundamentalMul R n L X.val Y.val) =
      ⁅FilippovAlgebra.adExterior R n L X.val, FilippovAlgebra.adExterior R n L Y.val⁆
    exact FilippovAlgebra.adExterior_fundamentalMul_eq_lie R n L X.val Y.val

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp, grind =]
theorem adLeibnizHom_apply (X : FundamentalLeibniz R n L) :
    adLeibnizHom R n L X = FilippovAlgebra.adExterior R n L X.val := by rfl

end Basic
end FundamentalLeibniz

/-! ### 2. Kasymov Representations (`FilippovRepresentation`) -/

/-- A Kasymov representation of an `n`-ary Filippov algebra `L` over `R` on an `R`-module `V`,
given by an alternating `(n - 1)`-multilinear action `L^{n-1} → End_R(V)` compatible with the
fundamental multiplication and nested `n`-ary brackets. -/
structure FilippovRepresentation (R : Type*) (n : ℕ) (L : Type*) (V : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
    [AddCommGroup V] [Module R V] where
  /-- Underlying alternating `(n - 1)`-multilinear operator map `L^{n-1} → End_R(V)`. -/
  toAlternatingMap : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V
  /-- First Kasymov axiom: operator commutators match the fundamental multiplication. -/
  commutator_eq' (x y : Fin (n - 1) → L) :
    toAlternatingMap x ∘ₗ toAlternatingMap y - toAlternatingMap y ∘ₗ toAlternatingMap x =
      ∑ i : Fin (n - 1),
        toAlternatingMap (Function.update y i (FilippovAlgebra.adAlternating R n L x (y i)))
  /-- Second Kasymov axiom: compatibility with inserting an `n`-ary bracket in slot `k`. -/
  map_update_bracket' (x : Fin (n - 1) → L) (k : Fin (n - 1)) (y : Fin n → L) :
    toAlternatingMap (Function.update x k (FilippovAlgebra.bracket R y)) =
      ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
        (toAlternatingMap (FilippovAlgebra.removeNth i y) ∘ₗ
          toAlternatingMap (Function.update x k (y i)))

namespace FilippovRepresentation

section Basic
variable {R : Type*} {n : ℕ} {L V : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
  [AddCommGroup V] [Module R V]

@[ext]
theorem ext {ρ₁ ρ₂ : FilippovRepresentation R n L V}
    (h : ∀ x : Fin (n - 1) → L, ρ₁.toAlternatingMap x = ρ₂.toAlternatingMap x) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr 1; exact AlternatingMap.ext h

/-- Extensionality of `FilippovRepresentation` via equality of `toAlternatingMap`. -/
theorem toAlternatingMap_injective :
    Function.Injective
      (FilippovRepresentation.toAlternatingMap (R := R) (n := n) (L := L) (V := V)) :=
  fun _ _ h ↦ ext fun x ↦ congr($h x)

/-- First Kasymov representation axiom on `(n - 1)`-tuples. -/
theorem commutator_eq (ρ : FilippovRepresentation R n L V) (x y : Fin (n - 1) → L) :
    ρ.toAlternatingMap x ∘ₗ ρ.toAlternatingMap y -
        ρ.toAlternatingMap y ∘ₗ ρ.toAlternatingMap x =
      ∑ i : Fin (n - 1),
        ρ.toAlternatingMap (Function.update y i (FilippovAlgebra.adAlternating R n L x (y i))) :=
  ρ.commutator_eq' x y

/-- Second Kasymov representation axiom on `(n - 1)`-tuples in slot `k : Fin (n - 1)`. -/
theorem map_update_bracket (ρ : FilippovRepresentation R n L V) (x : Fin (n - 1) → L)
    (k : Fin (n - 1)) (y : Fin n → L) :
    ρ.toAlternatingMap (Function.update x k (FilippovAlgebra.bracket R y)) =
      ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
        (ρ.toAlternatingMap (FilippovAlgebra.removeNth i y) ∘ₗ
          ρ.toAlternatingMap (Function.update x k (y i))) :=
  ρ.map_update_bracket' x k y

/-- Universal lift of `ρ` to an `R`-linear action `⋀[R]^(n - 1) L →ₗ[R] Module.End R V`. -/
noncomputable def exteriorAct (ρ : FilippovRepresentation R n L V) :
    ⋀[R]^(n - 1) L →ₗ[R] Module.End R V :=
  exteriorPower.alternatingMapLinearEquiv ρ.toAlternatingMap

/-- Definitional unfolding of `FilippovRepresentation.exteriorAct`. -/
theorem exteriorAct_def (ρ : FilippovRepresentation R n L V) :
    ρ.exteriorAct = exteriorPower.alternatingMapLinearEquiv ρ.toAlternatingMap := by rfl

@[simp, grind =]
theorem exteriorAct_ιMulti (ρ : FilippovRepresentation R n L V) (x : Fin (n - 1) → L) :
    ρ.exteriorAct (exteriorPower.ιMulti R (n - 1) x) = ρ.toAlternatingMap x := by
  rw [exteriorAct_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

@[simp]
theorem compAlternatingMap_exteriorAct (ρ : FilippovRepresentation R n L V) :
    ρ.exteriorAct.compAlternatingMap (exteriorPower.ιMulti R (n - 1)) = ρ.toAlternatingMap := by
  rw [exteriorAct_def, exteriorPower.alternatingMapLinearEquiv_comp_ιMulti]

/-- Lifted commutator identity `[ρ(X), ρ(Y)] = ρ(X ∘ Y)` on `⋀[R]^(n - 1) L`. -/
theorem exteriorAct_commutator (ρ : FilippovRepresentation R n L V)
    (X Y : ⋀[R]^(n - 1) L) :
    ρ.exteriorAct X ∘ₗ ρ.exteriorAct Y - ρ.exteriorAct Y ∘ₗ ρ.exteriorAct X =
      ρ.exteriorAct (FilippovAlgebra.fundamentalMul R n L X Y) := by
  let B₁ : ⋀[R]^(n - 1) L →ₗ[R] ⋀[R]^(n - 1) L →ₗ[R] Module.End R V :=
    LinearMap.mk₂ R (fun A B ↦ ρ.exteriorAct A ∘ₗ ρ.exteriorAct B -
      ρ.exteriorAct B ∘ₗ ρ.exteriorAct A)
      (fun A₁ A₂ B ↦ by ext v; simp [sub_add_sub_comm])
      (fun c A B ↦ by ext v; simp [smul_sub])
      (fun A B₁ B₂ ↦ by ext v; simp [sub_add_sub_comm])
      (fun c A B ↦ by ext v; simp [smul_sub])
  let B₂ : ⋀[R]^(n - 1) L →ₗ[R] ⋀[R]^(n - 1) L →ₗ[R] Module.End R V :=
    LinearMap.mk₂ R (fun A B ↦ ρ.exteriorAct (FilippovAlgebra.fundamentalMul R n L A B))
      (fun A₁ A₂ B ↦ by simp [map_add])
      (fun c A B ↦ by simp [map_smul])
      (fun A B₁ B₂ ↦ by simp [map_add])
      (fun c A B ↦ by simp [map_smul])
  suffices hB : B₁ = B₂ from congr($hB X Y)
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun x ↦ ?_)
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun y ↦ ?_)
  simp only [B₁, B₂, LinearMap.compAlternatingMap_apply, LinearMap.mk₂_apply,
    exteriorAct_ιMulti, FilippovAlgebra.fundamentalMul_apply_ιMulti,
    FilippovAlgebra.adExterior_ιMulti, map_sum]
  exact ρ.commutator_eq x y

/-- Lie-bracket form `⁅ρ(X), ρ(Y)⁆ = ρ(X ∘ Y)` on `⋀[R]^(n - 1) L`. -/
theorem exteriorAct_lie (ρ : FilippovRepresentation R n L V) (X Y : ⋀[R]^(n - 1) L) :
    ⁅ρ.exteriorAct X, ρ.exteriorAct Y⁆ =
      ρ.exteriorAct (FilippovAlgebra.fundamentalMul R n L X Y) := by
  rw [← ρ.exteriorAct_commutator]
  ext v; simp [Ring.lie_def]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Any Kasymov representation `ρ` lifts to a `LeibnizHom` from `FundamentalLeibniz R n L`
into `Module.End R V`. -/
noncomputable def exteriorActLeibnizHom (ρ : FilippovRepresentation R n L V) :
    LeibnizHom R (FundamentalLeibniz R n L) (Module.End R V) where
  toLinearMap := ρ.exteriorAct ∘ₗ (FundamentalLeibniz.linearEquiv R n L).symm.toLinearMap
  map_lie' {X Y} := by
    change ρ.exteriorAct (FilippovAlgebra.fundamentalMul R n L X.val Y.val) =
      ⁅ρ.exteriorAct X.val, ρ.exteriorAct Y.val⁆
    exact (ρ.exteriorAct_lie X.val Y.val).symm

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp, grind =]
theorem exteriorActLeibnizHom_apply (ρ : FilippovRepresentation R n L V)
    (X : FundamentalLeibniz R n L) :
    ρ.exteriorActLeibnizHom X = ρ.exteriorAct X.val := by rfl

end Basic

section Constructors
variable {R : Type*} {L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module R V]

/-- Last-slot form of the second Kasymov axiom for `n = m + 2`. -/
theorem map_snoc_bracket {m : ℕ} [FilippovAlgebra R (m + 2) L]
    (ρ : FilippovRepresentation R (m + 2) L V) (x : Fin m → L) (y : Fin (m + 2) → L) :
    ρ.toAlternatingMap (Fin.snoc x (FilippovAlgebra.bracket R y)) =
      ∑ i : Fin (m + 2), (-1 : R) ^ (m + 1 - i.val) •
        (ρ.toAlternatingMap (i.removeNth y) ∘ₗ ρ.toAlternatingMap (Fin.snoc x (y i))) := by
  have h := ρ.map_update_bracket (Fin.snoc x 0) (Fin.last m) y
  simp only [Fin.update_snoc_last, FilippovAlgebra.removeNth_succ] at h
  exact h

/-- Construct a `FilippovRepresentation R (m + 2) L V` by checking the second Kasymov axiom only
in the final slot `Fin.snoc x (bracket R y)`. -/
def ofSnoc {m : ℕ} [FilippovAlgebra R (m + 2) L]
    (ρ : L [⋀^Fin (m + 1)]→ₗ[R] Module.End R V)
    (hcomm : ∀ x y : Fin (m + 1) → L,
      ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x =
        ∑ i : Fin (m + 1),
          ρ (Function.update y i (FilippovAlgebra.adAlternating R (m + 2) L x (y i))))
    (hsnoc : ∀ (x : Fin m → L) (y : Fin (m + 2) → L),
      ρ (Fin.snoc x (FilippovAlgebra.bracket R y)) =
        ∑ i : Fin (m + 2), (-1 : R) ^ (m + 1 - i.val) •
          (ρ (i.removeNth y) ∘ₗ ρ (Fin.snoc x (y i)))) :
    FilippovRepresentation R (m + 2) L V where
  toAlternatingMap := ρ
  commutator_eq' := hcomm
  map_update_bracket' x k y := by
    rw [← ρ.smul_map_snoc_removeNth k x (FilippovAlgebra.bracket R y), hsnoc (k.removeNth x) y,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FilippovAlgebra.removeNth_succ, smul_comm, ← LinearMap.comp_smul,
      ρ.smul_map_snoc_removeNth k x (y i)]
    rfl

@[simp]
theorem toAlternatingMap_ofSnoc {m : ℕ} [FilippovAlgebra R (m + 2) L]
    (ρ : L [⋀^Fin (m + 1)]→ₗ[R] Module.End R V) (hcomm hsnoc) :
    (ofSnoc ρ hcomm hsnoc).toAlternatingMap = ρ := by rfl

/-- Construct a `FilippovRepresentation R n L V` (`2 ≤ n`) by checking the second Kasymov axiom
only in the final slot `⟨n - 2, _⟩ : Fin (n - 1)`. -/
def ofLastSlot :
    {n : ℕ} → (hn : 2 ≤ n) → [FilippovAlgebra R n L] →
      (ρ : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) →
      (∀ x y : Fin (n - 1) → L,
        ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x =
          ∑ i : Fin (n - 1),
            ρ (Function.update y i (FilippovAlgebra.adAlternating R n L x (y i)))) →
      (∀ (x : Fin (n - 1) → L) (y : Fin n → L),
        ρ (Function.update x ⟨n - 2, by omega⟩ (FilippovAlgebra.bracket R y)) =
          ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
            (ρ (FilippovAlgebra.removeNth i y) ∘ₗ
              ρ (Function.update x ⟨n - 2, by omega⟩ (y i)))) →
      FilippovRepresentation R n L V
  | 0, hn, _, _, _, _ => absurd hn (by omega)
  | 1, hn, _, _, _, _ => absurd hn (by omega)
  | m + 2, _, _, ρ, hcomm, hlast =>
    ofSnoc ρ hcomm fun x y ↦ by
      have hlast' := hlast (Fin.snoc x 0) y
      have hidx : (⟨m + 2 - 2, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
      simp only [hidx, Fin.update_snoc_last, FilippovAlgebra.removeNth_succ] at hlast'
      exact hlast'

@[simp]
theorem toAlternatingMap_ofLastSlot {n : ℕ} (hn : 2 ≤ n) [FilippovAlgebra R n L]
    (ρ : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) (hcomm hlast) :
    (ofLastSlot hn ρ hcomm hlast).toAlternatingMap = ρ := by
  rcases n with _ | _ | m
  · omega
  · omega
  · rfl

end Constructors

section StandardRepresentations
variable (R : Type*)

/-- Trivial (zero) Kasymov representation of `L` on `V`. -/
def zero (n : ℕ) (L V : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
    [AddCommGroup V] [Module R V] : FilippovRepresentation R n L V where
  toAlternatingMap := 0
  commutator_eq' _ _ := by simp
  map_update_bracket' _ _ _ := by simp

@[simp, grind =]
theorem toAlternatingMap_zero (n : ℕ) (L V : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
    [AddCommGroup V] [Module R V] :
    (zero R n L V).toAlternatingMap = 0 := by rfl

@[simp, grind =]
theorem exteriorAct_zero (n : ℕ) (L V : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
    [AddCommGroup V] [Module R V] :
    (zero R n L V).exteriorAct = 0 := by
  simp [exteriorAct_def]

private theorem snoc_snoc_swap {m : ℕ} {α : Type*} (x : Fin m → α) (a b : α) :
    Fin.snoc (Fin.snoc x a) b ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) =
      Fin.snoc (Fin.snoc x b) a := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [Equiv.swap_apply_right]
  · refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp [Equiv.swap_apply_left]
    · have h1 : r.castSucc.castSucc ≠ (Fin.last m).castSucc :=
        (Fin.castSucc_injective (m + 1)).ne (Fin.castSucc_lt_last r).ne
      have h2 : r.castSucc.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Adjoint Kasymov representation of an `n`-ary Filippov algebra `L` on itself. -/
def adjoint :
    (n : ℕ) → (L : Type*) → [CommRing R] → [AddCommGroup L] → [Module R L] →
      [FilippovAlgebra R n L] → FilippovRepresentation R n L L
  | 0, L, _, _, _, _ =>
    { toAlternatingMap := FilippovAlgebra.adAlternating R 0 L
      commutator_eq' := fun x y ↦ by
        have hxy : x = y := funext fun i ↦ i.elim0
        rw [hxy, sub_self]
        exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
      map_update_bracket' := fun _ k _ ↦ k.elim0 }
  | 1, L, _, _, _, _ =>
    { toAlternatingMap := FilippovAlgebra.adAlternating R 1 L
      commutator_eq' := fun x y ↦ by
        have hxy : x = y := funext fun i ↦ i.elim0
        rw [hxy, sub_self]
        exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
      map_update_bracket' := fun _ k _ ↦ k.elim0 }
  | m + 2, L, _, _, _, _ =>
    ofSnoc (FilippovAlgebra.adAlternating R (m + 2) L)
      (fun x y ↦ by
        have h := (FilippovAlgebra.adExterior_fundamentalMul R (m + 2) L
          (exteriorPower.ιMulti R (m + 2 - 1) x) (exteriorPower.ιMulti R (m + 2 - 1) y)).symm
        rw [FilippovAlgebra.adExterior_ιMulti, FilippovAlgebra.adExterior_ιMulti,
          FilippovAlgebra.fundamentalMul_ιMulti_ιMulti, map_sum] at h
        simp only [FilippovAlgebra.adExterior_ιMulti] at h
        exact h)
      (fun x y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
        change FilippovAlgebra.bracket R (Fin.snoc (Fin.snoc x (FilippovAlgebra.bracket R y)) z) =
          ∑ i : Fin (m + 2), (-1 : R) ^ (m + 1 - i.val) •
            FilippovAlgebra.bracket R
              (Fin.snoc (i.removeNth y)
                (FilippovAlgebra.bracket R (Fin.snoc (Fin.snoc x (y i)) z)))
        have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
        have hswap1 :
            FilippovAlgebra.bracket R (Fin.snoc (Fin.snoc x (FilippovAlgebra.bracket R y)) z) =
              -FilippovAlgebra.bracket R
                (Fin.snoc (Fin.snoc x z) (FilippovAlgebra.bracket R y)) := by
          rw [← snoc_snoc_swap x z (FilippovAlgebra.bracket R y),
            FilippovAlgebra.bracket_swap R _ hne]
        rw [hswap1, FilippovAlgebra.bracket_snoc_bracket R (Fin.snoc x z) y,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hswap2 :
            FilippovAlgebra.bracket R (Fin.snoc (Fin.snoc x z) (y i)) =
              -FilippovAlgebra.bracket R (Fin.snoc (Fin.snoc x (y i)) z) := by
          rw [← snoc_snoc_swap x (y i) z, FilippovAlgebra.bracket_swap R _ hne]
        rw [hswap2, (FilippovAlgebra.bracket R).map_update_neg, neg_neg,
          ← FilippovAlgebra.smul_bracket_snoc_removeNth R i y])

@[simp, grind =]
theorem toAlternatingMap_adjoint (n : ℕ) (L : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] :
    (adjoint R n L).toAlternatingMap = FilippovAlgebra.adAlternating R n L := by
  rcases n with _ | _ | m <;> rfl

@[simp, grind =]
theorem exteriorAct_adjoint (n : ℕ) (L : Type*) [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] :
    (adjoint R n L).exteriorAct = FilippovAlgebra.adExterior R n L := by
  ext x; simp [exteriorAct_def]

end StandardRepresentations
end FilippovRepresentation

/-! ### 3. Kasymov Semi-Direct Products (`FilippovSemidirect`) -/

namespace FilippovAlgebra

section SemidirectBracket
variable {R : Type*} {L V : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

private def semidirectUncurryAux {m : ℕ}
    (ρ : L [⋀^Fin m]→ₗ[R] Module.End R V) :
    (L × V) →ₗ[R] (L × V) [⋀^Fin m]→ₗ[R] V where
  toFun z₀ :=
    (LinearMap.applyₗ z₀.2).compAlternatingMap (ρ.compLinearMap (LinearMap.fst R L V))
  map_add' z₁ z₂ := by ext w; simp
  map_smul' c z₀ := by ext w; simp

/-- Candidate semi-direct product `n`-ary alternating bracket on `L × V` associated to an
alternating `(n - 1)`-multilinear operator map `ρ : L^{n-1} → End_R(V)`. -/
def semidirectBracket :
    {n : ℕ} → [FilippovAlgebra R n L] →
      (L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) → (L × V) [⋀^Fin n]→ₗ[R] (L × V)
  | 0, _, _ =>
    (LinearMap.inl R L V).compAlternatingMap
      ((bracket R (n := 0)).compLinearMap (LinearMap.fst R L V))
  | m + 1, _, ρ =>
    (LinearMap.inl R L V).compAlternatingMap
      ((bracket R (n := m + 1)).compLinearMap (LinearMap.fst R L V)) +
    ((LinearMap.inr R L V).compAlternatingMap
      ((-1 : R) ^ m • AlternatingMap.alternatizeUncurryFin (semidirectUncurryAux ρ)) :
        (L × V) [⋀^Fin (m + 1)]→ₗ[R] (L × V))

@[simp, grind =]
theorem fst_semidirectBracket {n : ℕ} [FilippovAlgebra R n L]
    (ρ : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) (z : Fin n → L × V) :
    (semidirectBracket ρ z).1 = bracket R (Prod.fst ∘ z) := by
  rcases n with _ | m
  · rfl
  · simp [semidirectBracket, Function.comp_def]

@[simp, grind =]
theorem snd_semidirectBracket {n : ℕ} [FilippovAlgebra R n L]
    (ρ : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) (z : Fin n → L × V) :
    (semidirectBracket ρ z).2 =
      ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
        ρ (removeNth i (Prod.fst ∘ z)) (z i).2 := by
  rcases n with _ | m
  · simp [semidirectBracket]
  · change (0 : V) + ((-1 : R) ^ m •
        AlternatingMap.alternatizeUncurryFin (semidirectUncurryAux ρ) z) = _
    rw [zero_add, AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (-1 : R) ^ m • ((-1 : ℤ) ^ (i : ℕ) • ρ (Prod.fst ∘ i.removeNth z) (z i).2) =
      (-1 : R) ^ (m - i.val) • ρ (i.removeNth (Prod.fst ∘ z)) (z i).2
    have h1 : ((-1 : ℤ) ^ (i : ℕ)) • ρ (Prod.fst ∘ i.removeNth z) (z i).2 =
        ((-1 : R) ^ (i : ℕ)) • ρ (i.removeNth (Prod.fst ∘ z)) (z i).2 := by
      rw [← Int.cast_smul_eq_zsmul R]; push_cast; rfl
    rw [h1, smul_smul, ← pow_add]
    have hexp : m + (i : ℕ) = 2 * i.val + (m - i.val) := by omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Explicit pair formula for `FilippovAlgebra.semidirectBracket`. -/
theorem semidirectBracket_apply {n : ℕ} [FilippovAlgebra R n L]
    (ρ : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) (z : Fin n → L × V) :
    semidirectBracket ρ z =
      (bracket R (Prod.fst ∘ z),
        ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
          ρ (removeNth i (Prod.fst ∘ z)) (z i).2) :=
  Prod.ext (fst_semidirectBracket ρ z) (snd_semidirectBracket ρ z)

private theorem alternating_filippov_iff_snoc {m : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (B : M [⋀^Fin (m + 1)]→ₗ[R] M) :
    (∀ (z w : Fin (m + 1) → M) (k : Fin (m + 1)),
      B (Function.update z k (B w)) =
        ∑ i : Fin (m + 1), B (Function.update w i (B (Function.update z k (w i))))) ↔
    (∀ (u : Fin m → M) (w : Fin (m + 1) → M),
      B (Fin.snoc u (B w)) =
        ∑ i : Fin (m + 1), B (Function.update w i (B (Fin.snoc u (w i))))) := by
  constructor
  · intro h u w
    simpa only [Fin.update_snoc_last] using h (Fin.snoc u 0) w (Fin.last m)
  · intro h z w k
    rw [← B.smul_map_snoc_removeNth k z (B w), h (k.removeNth z) w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← B.map_update_smul, B.smul_map_snoc_removeNth k z (w i)]

private theorem castSucc_removeNth_snoc {q : ℕ} {α : Type*} (r : Fin (q + 1))
    (x : Fin (q + 1) → α) (z : α) :
    r.castSucc.removeNth (Fin.snoc (α := fun _ ↦ α) x z) =
      Fin.snoc (α := fun _ ↦ α) (r.removeNth x) z := by
  ext t
  refine Fin.lastCases ?_ (fun p ↦ ?_) t
  · have hle : r.castSucc ≤ (Fin.last q).castSucc :=
      Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r)
    simp [Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hle]
  · rcases lt_or_ge p.castSucc r with hlt | hge
    · have hlt' : p.castSucc.castSucc < r.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
      simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ hlt,
        Fin.succAbove_of_castSucc_lt _ _ hlt']
    · have hge' : r.castSucc ≤ p.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hge
      rw [Fin.snoc_castSucc]
      simp only [Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hge,
        Fin.succAbove_of_le_castSucc _ _ hge', ← Fin.castSucc_succ, Fin.snoc_castSucc]

private theorem removeNth_update_succAbove {q : ℕ} {α : Type*} (j : Fin (q + 1))
    (t : Fin q) (y : Fin (q + 1) → α) (v : α) :
    j.removeNth (Function.update y (j.succAbove t) v) = Function.update (j.removeNth y) t v := by
  ext s
  rcases eq_or_ne s t with rfl | hst
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, hst, (Fin.succAbove_right_injective).ne hst]

private theorem snd_semidirectBracket_snoc_sub {m : ℕ} [FilippovAlgebra R (m + 2) L]
    (ρ : L [⋀^Fin (m + 1)]→ₗ[R] Module.End R V)
    (u : Fin (m + 1) → L × V) (w : Fin (m + 2) → L × V) :
    (semidirectBracket ρ (Fin.snoc u (semidirectBracket ρ w))).2 -
      (∑ i : Fin (m + 2), semidirectBracket ρ
        (Function.update w i (semidirectBracket ρ (Fin.snoc u (w i))))).2 =
    (∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
      (ρ (Fin.snoc (r.removeNth (Prod.fst ∘ u)) (bracket R (Prod.fst ∘ w))) -
        ∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
          (ρ (j.removeNth (Prod.fst ∘ w)) ∘ₗ
            ρ (Fin.snoc (r.removeNth (Prod.fst ∘ u)) ((w j).1)))) ((u r).2)) +
    (∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
      ((ρ (Prod.fst ∘ u) ∘ₗ ρ (j.removeNth (Prod.fst ∘ w)) -
          ρ (j.removeNth (Prod.fst ∘ w)) ∘ₗ ρ (Prod.fst ∘ u)) -
        ∑ t : Fin (m + 1),
          ρ (Function.update (j.removeNth (Prod.fst ∘ w)) t
            (adAlternating R (m + 2) L (Prod.fst ∘ u)
              ((j.removeNth (Prod.fst ∘ w)) t)))) ((w j).2)) := by
  let x : Fin (m + 1) → L := Prod.fst ∘ u
  let y : Fin (m + 2) → L := Prod.fst ∘ w
  have hcomp_snoc (q : Fin (m + 1) → L × V) (p : L × V) :
      Prod.fst ∘ Fin.snoc q p = Fin.snoc (Prod.fst ∘ q) p.1 := by
    ext j; refine Fin.lastCases (by simp) (fun k ↦ by simp) j
  have hcomp_upd (q : Fin (m + 2) → L × V) (i : Fin (m + 2)) (p : L × V) :
      Prod.fst ∘ Function.update q i p = Function.update (Prod.fst ∘ q) i p.1 := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
  have hexp0 : m + 1 + 1 - 1 - (m + 1) = 0 := by omega
  have hlhs :
      (semidirectBracket ρ (Fin.snoc u (semidirectBracket ρ w))).2 =
        (∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
          ρ (Fin.snoc (r.removeNth x) (bracket R y)) (u r).2) +
        (∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
          ρ x (ρ (j.removeNth y) (w j).2)) := by
    rw [snd_semidirectBracket, hcomp_snoc, fst_semidirectBracket, Fin.sum_univ_castSucc]
    simp only [removeNth_succ, Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, hexp0,
      pow_zero, one_smul, Fin.removeNth_last, Fin.snoc_last, Fin.init_snoc, snd_semidirectBracket,
      map_sum, map_smul, castSucc_removeNth_snoc]
    rfl
  have hrhs :
      (∑ i : Fin (m + 2), semidirectBracket ρ
        (Function.update w i (semidirectBracket ρ (Fin.snoc u (w i))))).2 =
        (∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
          ∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
            ρ (j.removeNth y) (ρ (Fin.snoc (r.removeNth x) (w j).1) (u r).2)) +
        (∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
          (ρ (j.removeNth y) (ρ x (w j).2) +
            ∑ t : Fin (m + 1),
              ρ (Function.update (j.removeNth y) t
                (adAlternating R (m + 2) L x ((j.removeNth y) t))) (w j).2)) := by
    rw [Prod.snd_sum]
    simp_rw [snd_semidirectBracket, removeNth_succ, hcomp_upd, fst_semidirectBracket, hcomp_snoc]
    rw [Finset.sum_comm]
    have hsplit : ∀ j : Fin (m + 2),
        (∑ i : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
          ρ (j.removeNth (Function.update y i (bracket R (Fin.snoc x (w i).1))))
            (Function.update w i (semidirectBracket ρ (Fin.snoc u (w i))) j).2) =
        ((-1 : R) ^ (m + 1 - j.val) •
          ∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
            ρ (j.removeNth y) (ρ (Fin.snoc (r.removeNth x) (w j).1) (u r).2)) +
        ((-1 : R) ^ (m + 1 - j.val) •
          (ρ (j.removeNth y) (ρ x (w j).2) +
            ∑ t : Fin (m + 1),
              ρ (Function.update (j.removeNth y) t
                (adAlternating R (m + 2) L x ((j.removeNth y) t))) (w j).2)) := by
      intro j
      rw [← Finset.smul_sum, Fin.sum_univ_succAbove _ j]
      have hdiag_rem : j.removeNth (Function.update y j (bracket R (Fin.snoc x (w j).1))) =
          j.removeNth y := by
        ext t; simp [Fin.removeNth, Fin.succAbove_ne]
      have hdiag :
          ρ (j.removeNth (Function.update y j (bracket R (Fin.snoc x (w j).1))))
            (Function.update w j (semidirectBracket ρ (Fin.snoc u (w j))) j).2 =
          (∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
            ρ (j.removeNth y) (ρ (Fin.snoc (r.removeNth x) (w j).1) (u r).2)) +
          ρ (j.removeNth y) (ρ x (w j).2) := by
        rw [hdiag_rem, Function.update_self, snd_semidirectBracket, hcomp_snoc,
          Fin.sum_univ_castSucc, map_add, map_sum]
        simp only [removeNth_succ, Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last,
          hexp0, pow_zero, one_smul, Fin.removeNth_last, Fin.snoc_last, Fin.init_snoc, map_smul,
          castSucc_removeNth_snoc]
        rfl
      have hoff :
          (∑ t : Fin (m + 1),
            ρ (j.removeNth (Function.update y (j.succAbove t)
                (bracket R (Fin.snoc x (w (j.succAbove t)).1))))
              (Function.update w (j.succAbove t)
                (semidirectBracket ρ (Fin.snoc u (w (j.succAbove t)))) j).2) =
          ∑ t : Fin (m + 1),
            ρ (Function.update (j.removeNth y) t
              (adAlternating R (m + 2) L x ((j.removeNth y) t))) (w j).2 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Function.update_of_ne (Fin.succAbove_ne j t).symm, removeNth_update_succAbove]
        rfl
      rw [hdiag, hoff, add_assoc, smul_add]
    refine (Finset.sum_congr rfl fun j _ ↦ hsplit j).trans ?_
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm]
  rw [hlhs, hrhs]
  have h1 :
      (∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
          ρ (Fin.snoc (r.removeNth x) (bracket R y)) (u r).2) -
        (∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
          ∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
            ρ (j.removeNth y) (ρ (Fin.snoc (r.removeNth x) (w j).1) (u r).2)) =
      ∑ r : Fin (m + 1), (-1 : R) ^ (m + 1 - r.val) •
        (ρ (Fin.snoc (r.removeNth x) (bracket R y)) -
          ∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
            (ρ (j.removeNth y) ∘ₗ ρ (Fin.snoc (r.removeNth x) (w j).1))) (u r).2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [LinearMap.sub_apply, LinearMap.sum_apply, smul_sub]
  have h2 :
      (∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) • ρ x (ρ (j.removeNth y) (w j).2)) -
        (∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
          (ρ (j.removeNth y) (ρ x (w j).2) +
            ∑ t : Fin (m + 1),
              ρ (Function.update (j.removeNth y) t
                (adAlternating R (m + 2) L x ((j.removeNth y) t))) (w j).2)) =
      ∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
        ((ρ x ∘ₗ ρ (j.removeNth y) - ρ (j.removeNth y) ∘ₗ ρ x) -
          ∑ t : Fin (m + 1),
            ρ (Function.update (j.removeNth y) t
              (adAlternating R (m + 2) L x ((j.removeNth y) t)))) (w j).2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [LinearMap.sub_apply, LinearMap.sum_apply, smul_sub, sub_sub]
  rw [add_sub_add_comm, h1, h2]

/-- Kasymov's theorem: `semidirectBracket ρ` satisfies the `n`-ary Filippov identity on `L × V`
if and only if `ρ` satisfies the two Kasymov representation axioms. -/
theorem semidirectBracket_filippov_iff {n : ℕ} [FilippovAlgebra R n L]
    (ρ : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) :
    (∀ (z w : Fin n → L × V) (k : Fin n),
      semidirectBracket ρ (Function.update z k (semidirectBracket ρ w)) =
        ∑ i : Fin n, semidirectBracket ρ
          (Function.update w i (semidirectBracket ρ (Function.update z k (w i))))) ↔
      (∀ x y : Fin (n - 1) → L,
        ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x =
          ∑ i : Fin (n - 1), ρ (Function.update y i (adAlternating R n L x (y i)))) ∧
      (∀ (x : Fin (n - 1) → L) (k : Fin (n - 1)) (y : Fin n → L),
        ρ (Function.update x k (bracket R y)) =
          ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
            (ρ (removeNth i y) ∘ₗ ρ (Function.update x k (y i)))) := by
  rcases n with _ | _ | m
  · refine ⟨fun _ ↦ ⟨fun x y ↦ ?_, fun _ k _ ↦ k.elim0⟩, fun _ _ _ k ↦ k.elim0⟩
    have hxy : x = y := funext fun i ↦ i.elim0
    rw [hxy, sub_self]
    exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
  · constructor
    · refine fun _ ↦ ⟨fun x y ↦ ?_, fun _ k _ ↦ k.elim0⟩
      have hxy : x = y := funext fun i ↦ i.elim0
      rw [hxy, sub_self]
      exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
    · intro _ z w k
      rw [Fin.eq_zero k, Fin.sum_univ_one]
      have hz : Function.update z 0 (w 0) = w := funext fun j ↦ by rw [Fin.eq_zero j]; simp
      have hw : ∀ p : L × V, Function.update z 0 p = Function.update w 0 p :=
        fun p ↦ funext fun j ↦ by rw [Fin.eq_zero j]; simp
      rw [hz, hw]
  · rw [alternating_filippov_iff_snoc]
    constructor
    · intro hfil
      have hcomm : ∀ x y' : Fin (m + 1) → L,
          ρ x ∘ₗ ρ y' - ρ y' ∘ₗ ρ x =
            ∑ t : Fin (m + 1),
              ρ (Function.update y' t (adAlternating R (m + 2) L x (y' t))) := by
        intro x y'
        ext v
        let u : Fin (m + 1) → L × V := fun r ↦ (x r, 0)
        let w : Fin (m + 2) → L × V :=
          fun j ↦ (Fin.snoc (α := fun _ ↦ L) y' 0 j, if j = Fin.last (m + 1) then v else 0)
        have hzero : (semidirectBracket ρ (Fin.snoc u (semidirectBracket ρ w))).2 -
            (∑ i : Fin (m + 2), semidirectBracket ρ
              (Function.update w i (semidirectBracket ρ (Fin.snoc u (w i))))).2 = 0 :=
          sub_eq_zero.mpr (congrArg Prod.snd (hfil u w))
        rw [snd_semidirectBracket_snoc_sub] at hzero
        have hu : Prod.fst ∘ u = x := rfl
        have hw : Prod.fst ∘ w = Fin.snoc (α := fun _ ↦ L) y' 0 := rfl
        simp only [u, w, hu, hw, map_zero, smul_zero, Finset.sum_const_zero, zero_add] at hzero
        rw [Fintype.sum_eq_single (Fin.last (m + 1)) (fun j hj ↦ by simp [hj])] at hzero
        simp only [↓reduceIte, Fin.val_last, Nat.sub_self, pow_zero, one_smul, Fin.removeNth_last,
          Fin.init_snoc] at hzero
        exact sub_eq_zero.mp ((LinearMap.sub_apply _ _ v).symm.trans hzero)
      have hsnoc : ∀ (x₀ : Fin m → L) (y : Fin (m + 2) → L),
          ρ (Fin.snoc x₀ (bracket R y)) =
            ∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
              (ρ (j.removeNth y) ∘ₗ ρ (Fin.snoc x₀ (y j))) := by
        intro x₀ y
        ext v
        let u : Fin (m + 1) → L × V :=
          fun r ↦ (Fin.snoc (α := fun _ ↦ L) x₀ 0 r, if r = Fin.last m then v else 0)
        let w : Fin (m + 2) → L × V := fun j ↦ (y j, 0)
        have hzero : (semidirectBracket ρ (Fin.snoc u (semidirectBracket ρ w))).2 -
            (∑ i : Fin (m + 2), semidirectBracket ρ
              (Function.update w i (semidirectBracket ρ (Fin.snoc u (w i))))).2 = 0 :=
          sub_eq_zero.mpr (congrArg Prod.snd (hfil u w))
        rw [snd_semidirectBracket_snoc_sub] at hzero
        have hu : Prod.fst ∘ u = Fin.snoc (α := fun _ ↦ L) x₀ 0 := rfl
        have hw : Prod.fst ∘ w = y := rfl
        simp only [u, w, hu, hw, map_zero, smul_zero, Finset.sum_const_zero, add_zero] at hzero
        rw [Fintype.sum_eq_single (Fin.last m) (fun r hr ↦ by simp [hr])] at hzero
        have hexp : m + 1 - (Fin.last m).val = 1 := by simp
        simp only [↓reduceIte, hexp, pow_one, neg_one_smul, Fin.removeNth_last, Fin.init_snoc,
          neg_eq_zero] at hzero
        exact sub_eq_zero.mp ((LinearMap.sub_apply _ _ v).symm.trans hzero)
      exact ⟨hcomm, (FilippovRepresentation.ofSnoc ρ hcomm hsnoc).map_update_bracket'⟩
    · rintro ⟨hcomm, hupd⟩ u w
      let ρRep : FilippovRepresentation R (m + 2) L V := ⟨ρ, hcomm, hupd⟩
      refine Prod.ext ?_ ?_
      · have hcomp_snoc (q : Fin (m + 1) → L × V) (p : L × V) :
            Prod.fst ∘ Fin.snoc q p = Fin.snoc (Prod.fst ∘ q) p.1 := by
          ext j; refine Fin.lastCases (by simp) (fun k ↦ by simp) j
        have hcomp_upd (q : Fin (m + 2) → L × V) (i : Fin (m + 2)) (p : L × V) :
            Prod.fst ∘ Function.update q i p = Function.update (Prod.fst ∘ q) i p.1 := by
          ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
        rw [fst_semidirectBracket, hcomp_snoc, fst_semidirectBracket, Prod.fst_sum]
        simp_rw [fst_semidirectBracket, hcomp_upd, fst_semidirectBracket, hcomp_snoc]
        exact bracket_snoc_bracket R (Prod.fst ∘ u) (Prod.fst ∘ w)
      · apply sub_eq_zero.mp
        rw [snd_semidirectBracket_snoc_sub]
        have h1 : ∀ r : Fin (m + 1),
            ρ (Fin.snoc (r.removeNth (Prod.fst ∘ u)) (bracket R (Prod.fst ∘ w))) -
              ∑ j : Fin (m + 2), (-1 : R) ^ (m + 1 - j.val) •
                (ρ (j.removeNth (Prod.fst ∘ w)) ∘ₗ
                  ρ (Fin.snoc (r.removeNth (Prod.fst ∘ u)) ((w j).1))) = 0 := fun r ↦
          sub_eq_zero.mpr (ρRep.map_snoc_bracket (r.removeNth (Prod.fst ∘ u)) (Prod.fst ∘ w))
        have h2 : ∀ j : Fin (m + 2),
            (ρ (Prod.fst ∘ u) ∘ₗ ρ (j.removeNth (Prod.fst ∘ w)) -
                ρ (j.removeNth (Prod.fst ∘ w)) ∘ₗ ρ (Prod.fst ∘ u)) -
              ∑ t : Fin (m + 1),
                ρ (Function.update (j.removeNth (Prod.fst ∘ w)) t
                  (adAlternating R (m + 2) L (Prod.fst ∘ u)
                    ((j.removeNth (Prod.fst ∘ w)) t))) = 0 :=
          fun j ↦ sub_eq_zero.mpr (hcomm (Prod.fst ∘ u) (j.removeNth (Prod.fst ∘ w)))
        simp [h1, h2]

/-- Existence of a `FilippovRepresentation` lifting `ρ` is equivalent to the Filippov identity for
`semidirectBracket ρ`. -/
theorem exists_filippovRepresentation_iff_semidirectBracket_filippov {n : ℕ}
    [FilippovAlgebra R n L] (ρ : L [⋀^Fin (n - 1)]→ₗ[R] Module.End R V) :
    (∃ ρRep : FilippovRepresentation R n L V, ρRep.toAlternatingMap = ρ) ↔
      (∀ (z w : Fin n → L × V) (k : Fin n),
        semidirectBracket ρ (Function.update z k (semidirectBracket ρ w)) =
          ∑ i : Fin n, semidirectBracket ρ
            (Function.update w i (semidirectBracket ρ (Function.update z k (w i))))) := by
  rw [semidirectBracket_filippov_iff]
  exact ⟨fun ⟨ρRep, h⟩ ↦ h ▸ ⟨ρRep.commutator_eq', ρRep.map_update_bracket'⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨ρ, h₁, h₂⟩, rfl⟩⟩

end SemidirectBracket
end FilippovAlgebra

/-- Underlying `R`-module wrapper `L ⋉_ρ V` for the Kasymov semi-direct product of an `n`-ary
Filippov algebra `L` with a representation `ρ : FilippovRepresentation R n L V`. -/
structure FilippovSemidirect {R : Type*} {n : ℕ} {L V : Type*}
    [CommRing R] [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
    [AddCommGroup V] [Module R V] (ρ : FilippovRepresentation R n L V) where
  /-- Construct an element `(fst, snd)` of `FilippovSemidirect ρ`. -/
  mk ::
  /-- `L`-component of an element of `FilippovSemidirect ρ`. -/
  fst : L
  /-- `V`-component of an element of `FilippovSemidirect ρ`. -/
  snd : V

namespace FilippovSemidirect
section Structure
variable {R : Type*} {n : ℕ} {L V : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [FilippovAlgebra R n L]
  [AddCommGroup V] [Module R V] (ρ : FilippovRepresentation R n L V)

@[ext]
theorem ext {a b : FilippovSemidirect ρ} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

/-- Additive commutative group structure on `FilippovSemidirect ρ`. -/
instance : AddCommGroup (FilippovSemidirect ρ) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul k a := ⟨k • a.fst, k • a.snd⟩
  zsmul k a := ⟨k • a.fst, k • a.snd⟩
  add_assoc _ _ _ := ext ρ (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext ρ (zero_add _) (zero_add _)
  add_zero _ := ext ρ (add_zero _) (add_zero _)
  nsmul_zero _ := ext ρ (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ _ _ := ext ρ (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext ρ (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' _ _ := ext ρ (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext ρ (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext ρ (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext ρ (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm _ _ := ext ρ (add_comm _ _) (add_comm _ _)

/-- `R`-module structure on `FilippovSemidirect ρ`. -/
instance : Module R (FilippovSemidirect ρ) where
  smul c a := ⟨c • a.fst, c • a.snd⟩
  one_smul _ := ext ρ (one_smul R _) (one_smul R _)
  mul_smul _ _ _ := ext ρ (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext ρ (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext ρ (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext ρ (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext ρ (zero_smul R _) (zero_smul R _)

@[simp] theorem fst_zero : (0 : FilippovSemidirect ρ).fst = 0 := by rfl

@[simp] theorem snd_zero : (0 : FilippovSemidirect ρ).snd = 0 := by rfl

@[simp] theorem fst_add (a b : FilippovSemidirect ρ) : (a + b).fst = a.fst + b.fst := by rfl

@[simp] theorem snd_add (a b : FilippovSemidirect ρ) : (a + b).snd = a.snd + b.snd := by rfl

@[simp] theorem fst_neg (a : FilippovSemidirect ρ) : (-a).fst = -a.fst := by rfl

@[simp] theorem snd_neg (a : FilippovSemidirect ρ) : (-a).snd = -a.snd := by rfl

@[simp] theorem fst_sub (a b : FilippovSemidirect ρ) : (a - b).fst = a.fst - b.fst := by rfl

@[simp] theorem snd_sub (a b : FilippovSemidirect ρ) : (a - b).snd = a.snd - b.snd := by rfl

@[simp] theorem fst_smul (c : R) (a : FilippovSemidirect ρ) : (c • a).fst = c • a.fst := by rfl

@[simp] theorem snd_smul (c : R) (a : FilippovSemidirect ρ) : (c • a).snd = c • a.snd := by rfl

/-- Canonical `R`-linear equivalence identifying `FilippovSemidirect ρ` with `L × V`. -/
def toProdLinearEquiv : FilippovSemidirect ρ ≃ₗ[R] L × V where
  toFun z := (z.fst, z.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toProdLinearEquiv_apply (z : FilippovSemidirect ρ) :
    toProdLinearEquiv ρ z = (z.fst, z.snd) := by rfl

@[simp] theorem toProdLinearEquiv_symm_apply (p : L × V) :
    (toProdLinearEquiv ρ).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Kasymov semi-direct product `FilippovAlgebra` structure on `FilippovSemidirect ρ`. -/
instance instFilippovAlgebra : FilippovAlgebra R n (FilippovSemidirect ρ) where
  bracket :=
    (toProdLinearEquiv ρ).symm.toLinearMap.compAlternatingMap
      ((FilippovAlgebra.semidirectBracket ρ.toAlternatingMap).compLinearMap
        (toProdLinearEquiv ρ).toLinearMap)
  filippov_top z w k := by
    apply (toProdLinearEquiv ρ).injective
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_sum]
    have hcomp (q : Fin n → FilippovSemidirect ρ) (i : Fin n) (p : FilippovSemidirect ρ) :
        (fun j ↦ toProdLinearEquiv ρ (Function.update q i p j)) =
          Function.update (toProdLinearEquiv ρ ∘ q) i (toProdLinearEquiv ρ p) :=
      funext fun j ↦ by rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp_rw [hcomp, LinearEquiv.apply_symm_apply]
    exact (FilippovAlgebra.semidirectBracket_filippov_iff ρ.toAlternatingMap).mpr
      ⟨ρ.commutator_eq', ρ.map_update_bracket'⟩ (toProdLinearEquiv ρ ∘ z)
      (toProdLinearEquiv ρ ∘ w) k

@[simp, grind =] theorem fst_bracket (z : Fin n → FilippovSemidirect ρ) :
    (FilippovAlgebra.bracket R z).fst = FilippovAlgebra.bracket R (fst ∘ z) := by
  change (FilippovAlgebra.semidirectBracket ρ.toAlternatingMap (toProdLinearEquiv ρ ∘ z)).1 = _
  rw [FilippovAlgebra.fst_semidirectBracket]; rfl

@[simp, grind =] theorem snd_bracket (z : Fin n → FilippovSemidirect ρ) :
    (FilippovAlgebra.bracket R z).snd =
      ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
        ρ.toAlternatingMap (FilippovAlgebra.removeNth i (fst ∘ z)) (z i).snd := by
  change (FilippovAlgebra.semidirectBracket ρ.toAlternatingMap (toProdLinearEquiv ρ ∘ z)).2 = _
  rw [FilippovAlgebra.snd_semidirectBracket]; rfl

/-- Explicit component formula for the Filippov bracket on `FilippovSemidirect ρ`. -/
theorem bracket_def (z : Fin n → FilippovSemidirect ρ) :
    FilippovAlgebra.bracket R z =
      ⟨FilippovAlgebra.bracket R (fst ∘ z),
        ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
          ρ.toAlternatingMap (FilippovAlgebra.removeNth i (fst ∘ z)) (z i).snd⟩ :=
  ext ρ (fst_bracket ρ z) (snd_bracket ρ z)

/-- Canonical injective Filippov algebra section `L → FilippovSemidirect ρ`, `x ↦ ⟨x, 0⟩`. -/
def inl : FilippovHom R n L (FilippovSemidirect ρ) where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_bracket' x := by ext <;> simp [Function.comp_def]

@[simp, grind =] theorem fst_inl (x : L) : (inl ρ x).fst = x := by rfl

@[simp, grind =] theorem snd_inl (x : L) : (inl ρ x).snd = 0 := by rfl

/-- `FilippovSemidirect.inl ρ` is injective. -/
theorem inl_injective : Function.Injective (inl ρ) := fun _ _ h ↦ congrArg fst h

/-- Canonical surjective Filippov algebra projection `FilippovSemidirect ρ → L`, `z ↦ z.fst`. -/
def fstHom : FilippovHom R n (FilippovSemidirect ρ) L where
  toFun := fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_bracket' z := fst_bracket ρ z

@[simp, grind =] theorem fstHom_apply (z : FilippovSemidirect ρ) : fstHom ρ z = z.fst := by rfl

/-- `FilippovSemidirect.fstHom ρ` is surjective. -/
theorem fstHom_surjective : Function.Surjective (fstHom ρ) := fun x ↦ ⟨inl ρ x, rfl⟩

@[simp] theorem fstHom_comp_inl : (fstHom ρ).comp (inl ρ) = FilippovHom.id R n L := by ext; rfl

/-- Canonical `R`-linear embedding `V →ₗ[R] FilippovSemidirect ρ`, `v ↦ ⟨0, v⟩`, realizing `V` as
the abelian ideal kernel of `fstHom ρ`. -/
def inrLinearMap : V →ₗ[R] FilippovSemidirect ρ where
  toFun v := ⟨0, v⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =]
theorem fst_inrLinearMap (v : V) : (inrLinearMap ρ v).fst = 0 := by rfl

@[simp, grind =]
theorem snd_inrLinearMap (v : V) : (inrLinearMap ρ v).snd = v := by rfl

/-- `FilippovSemidirect.inrLinearMap ρ` is injective. -/
theorem inrLinearMap_injective : Function.Injective (inrLinearMap ρ) :=
  fun _ _ h ↦ congrArg snd h

/-- Exactness at the middle term: `range (inrLinearMap ρ) = ker (fstHom ρ)`. -/
theorem range_inrLinearMap_eq_ker_fstHom :
    LinearMap.range (inrLinearMap ρ) = LinearMap.ker (fstHom ρ).toLinearMap := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.mem_ker, FilippovHom.toLinearMap_apply, fstHom_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ rfl, fun hz ↦ ⟨z.snd, ext ρ hz.symm rfl⟩⟩

/-- When `2 ≤ n`, the embedded submodule `V` is abelian inside `FilippovSemidirect ρ`. -/
theorem bracket_inrLinearMap_eq_zero (hn : 2 ≤ n) (v : Fin n → V) :
    FilippovAlgebra.bracket R (inrLinearMap ρ ∘ v) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hzero_fst : fst ∘ (inrLinearMap ρ ∘ v) = 0 := funext fun _ ↦ rfl
  ext
  · simp [hzero_fst]
  · simp only [snd_bracket, hzero_fst, FilippovAlgebra.removeNth_succ, snd_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : i.removeNth (0 : Fin (m + 2) → L) = 0 := funext fun _ ↦ rfl
    let _ : Nonempty (Fin (m + 2 - 1)) := ⟨⟨0, by omega⟩⟩
    rw [hi, AlternatingMap.map_zero, LinearMap.zero_apply, smul_zero]

end Structure
end FilippovSemidirect
end Algebra

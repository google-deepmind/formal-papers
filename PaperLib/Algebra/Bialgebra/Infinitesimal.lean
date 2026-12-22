module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Infinitesimal Bialgebras and Quillen's Primitive Filtration

This module develops coassociative nonunital coalgebras, Quillen's primitive filtration and
connected (conilpotent) coalgebras, iterated tensor power maps, iterated multiplications and
convolution operators, Joni–Rota and Loday–Ronco infinitesimal bialgebras, principal square-zero
derivations, unital-to-nonunital sign duality, and the multiplicativity of Quillen's primitive
filtration.

## Main declarations

- `InfinitesimalBialgebra.IsCoassociativeComul`, `InfinitesimalBialgebra.IteratedTensor`,
  `InfinitesimalBialgebra.iteratedComul`, `InfinitesimalBialgebra.prim`,
  `InfinitesimalBialgebra.primFiltration`, `InfinitesimalBialgebra.IsConnectedCoalgebra`:
  coassociativity, $(k+1)$-fold tensor powers, iterated coproducts, Quillen's primitive filtration,
  and connected coalgebras.
- `InfinitesimalBialgebra.iteratedTensorMap`, `InfinitesimalBialgebra.iteratedMul`,
  `InfinitesimalBialgebra.convMul`, `InfinitesimalBialgebra.convMulRight`,
  `InfinitesimalBialgebra.convMulLeft`, `InfinitesimalBialgebra.iteratedMulComul`: iterated tensor
  maps, iterated multiplications, and convolution operators.
- `InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra`,
  `InfinitesimalBialgebra.principalJoniRotaComul`,
  `InfinitesimalBialgebra.IsNonUnitalInfinitesimalBialgebra`,
  `InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra`: Joni–Rota and Loday–Ronco infinitesimal
  bialgebra predicates, sign duality, principal derivations, and filtration multiplicativity.

## References

* Pierre J. Clavier, Douglas Modesto, *Coalgebras, bialgebras and Rota-Baxter algebras from
  shuffles of rooted forests*, arXiv:2501.02557 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace InfinitesimalBialgebra

section CoassociativeCoalgebrasAndFiltration

variable {K C : Type*} [CommRing K] [AddCommGroup C] [Module K C]

/-- Let $C$ be a $K$-module. A $K$-linear map $\Delta : C \to_K C \otimes_K C$ is coassociative if
$\mathrm{assoc}_{K,C,C,C} \circ (\Delta \otimes \mathrm{id}_C) \circ \Delta =
(\mathrm{id}_C \otimes \Delta) \circ \Delta$. -/
def IsCoassociativeComul (Δ : C →ₗ[K] C ⊗[K] C) : Prop :=
  (TensorProduct.assoc K C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ = Δ.lTensor C ∘ₗ Δ

/-- Definitional unfolding of `InfinitesimalBialgebra.IsCoassociativeComul`. -/
theorem isCoassociativeComul_def (Δ : C →ₗ[K] C ⊗[K] C) :
    IsCoassociativeComul Δ =
      ((TensorProduct.assoc K C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ = Δ.lTensor C ∘ₗ Δ) := rfl

/-- Equational characterization of `InfinitesimalBialgebra.IsCoassociativeComul`. -/
@[simp, grind =] theorem isCoassociativeComul_iff (Δ : C →ₗ[K] C ⊗[K] C) :
    IsCoassociativeComul Δ ↔
      (TensorProduct.assoc K C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ = Δ.lTensor C ∘ₗ Δ := Iff.rfl

/-- Pointwise coassociativity equation on an element $x \in C$. -/
theorem IsCoassociativeComul.apply {Δ : C →ₗ[K] C ⊗[K] C} (hΔ : IsCoassociativeComul Δ) (x : C) :
    TensorProduct.assoc K C C C (Δ.rTensor C (Δ x)) = Δ.lTensor C (Δ x) :=
  LinearMap.congr_fun hΔ x

/-- The zero coproduct $0 : C \to_K C \otimes_K C$ is coassociative. -/
theorem isCoassociativeComul_zero : IsCoassociativeComul (0 : C →ₗ[K] C ⊗[K] C) :=
  LinearMap.ext fun _ ↦ by simp

/-- Negating a $K$-linear map $\Delta : C \to_K C \otimes_K C$ preserves coassociativity. -/
theorem isCoassociativeComul_neg_iff (Δ : C →ₗ[K] C ⊗[K] C) :
    IsCoassociativeComul (-Δ) ↔ IsCoassociativeComul Δ := by
  have hr : ((-Δ).rTensor C) ∘ₗ (-Δ) = Δ.rTensor C ∘ₗ Δ := LinearMap.ext fun _ ↦ by simp
  have hl : ((-Δ).lTensor C) ∘ₗ (-Δ) = Δ.lTensor C ∘ₗ Δ := LinearMap.ext fun _ ↦ by simp
  rw [isCoassociativeComul_iff, isCoassociativeComul_iff, hr, hl]

/-- In any counital $K$-coalgebra $C$, `Coalgebra.comul` satisfies
`InfinitesimalBialgebra.IsCoassociativeComul`. -/
theorem isCoassociativeComul_comul [Coalgebra K C] :
    IsCoassociativeComul (Coalgebra.comul (R := K) (A := C)) := Coalgebra.coassoc

variable (K C) in
/-- Auxiliary bundled family constructing the $(k+1)$-fold tensor power $C^{\otimes (k+1)}$
together with its `AddCommGroup` and `Module` structures at each step. -/
@[reducible] def iteratedTensorAux : ℕ → Σ (T : Type _), Σ (_ : AddCommGroup T), Module K T
  | 0 => ⟨C, inferInstance, inferInstance⟩
  | k + 1 =>
    let _ : AddCommGroup (iteratedTensorAux k).1 := (iteratedTensorAux k).2.1
    let _ : Module K (iteratedTensorAux k).1 := (iteratedTensorAux k).2.2
    ⟨(iteratedTensorAux k).1 ⊗[K] C, inferInstance, inferInstance⟩

/-- Additive commutative group structure on the $(k+1)$-fold tensor power. -/
instance instAddCommGroupIteratedTensorAux (k : ℕ) :
    AddCommGroup (iteratedTensorAux K C k).1 := (iteratedTensorAux K C k).2.1

/-- $K$-module structure on the $(k+1)$-fold tensor power. -/
instance instModuleIteratedTensorAux (k : ℕ) :
    Module K (iteratedTensorAux K C k).1 := (iteratedTensorAux K C k).2.2

variable (K C) in
/-- Left-associated $(k+1)$-fold tensor power $C^{\otimes (k+1)}$ over $K$. -/
abbrev IteratedTensor (k : ℕ) : Type _ := (iteratedTensorAux K C k).1

/-- Iterated coproduct $\Delta^{(k)} : C \to_K C^{\otimes (k+1)}$ over $K$. -/
def iteratedComul (Δ : C →ₗ[K] C ⊗[K] C) : ∀ k : ℕ, C →ₗ[K] IteratedTensor K C k
  | 0 => LinearMap.id
  | k + 1 => (iteratedComul Δ k).rTensor C ∘ₗ Δ

/-- The $0$-th iterated coproduct `iteratedComul Δ 0` is `LinearMap.id`. -/
@[simp, grind =] theorem iteratedComul_zero (Δ : C →ₗ[K] C ⊗[K] C) :
    iteratedComul Δ 0 = LinearMap.id := rfl

/-- Recursive step expressing `iteratedComul Δ (k + 1)` as
`(iteratedComul Δ k).rTensor C ∘ₗ Δ`. -/
@[simp, grind =] theorem iteratedComul_succ (Δ : C →ₗ[K] C ⊗[K] C) (k : ℕ) :
    iteratedComul Δ (k + 1) = (iteratedComul Δ k).rTensor C ∘ₗ Δ := rfl

/-- Submodule $\mathrm{Prim}(C) = \ker(\Delta)$ of primitive elements of $(C, \Delta)$. -/
def prim (Δ : C →ₗ[K] C ⊗[K] C) : Submodule K C := LinearMap.ker Δ

/-- Definitional unfolding of `InfinitesimalBialgebra.prim`. -/
theorem prim_def (Δ : C →ₗ[K] C ⊗[K] C) : prim Δ = LinearMap.ker Δ := rfl

/-- An element `x : C` lies in `prim Δ` if and only if `Δ x = 0`. -/
@[simp, grind =] theorem mem_prim_iff (Δ : C →ₗ[K] C ⊗[K] C) (x : C) : x ∈ prim Δ ↔ Δ x = 0 :=
  LinearMap.mem_ker

/-- Quillen's primitive filtration $F_p C$ on $(C, \Delta)$, defined recursively by $F_0 C = \bot$
and $F_{p+1} C = \Delta^{-1}(\mathrm{im}(F_p C \otimes_K F_p C \to C \otimes_K C))$. -/
def primFiltration (Δ : C →ₗ[K] C ⊗[K] C) : ℕ → Submodule K C
  | 0 => ⊥
  | p + 1 => Submodule.comap Δ (LinearMap.range
      (TensorProduct.map (primFiltration Δ p).subtype (primFiltration Δ p).subtype))

/-- The $0$-th primitive filtration submodule `primFiltration Δ 0` is `⊥`. -/
@[simp, grind =] theorem primFiltration_zero (Δ : C →ₗ[K] C ⊗[K] C) : primFiltration Δ 0 = ⊥ := rfl

/-- Recursive step equation for Quillen's primitive filtration $F_{p+1} C$. -/
theorem primFiltration_succ (Δ : C →ₗ[K] C ⊗[K] C) (p : ℕ) :
    primFiltration Δ (p + 1) = Submodule.comap Δ (LinearMap.range
      (TensorProduct.map (primFiltration Δ p).subtype (primFiltration Δ p).subtype)) := rfl

/-- Membership in $F_{p+1} C$ holds iff $\Delta(x)$ lies in the image of $F_p C \otimes_K F_p C$. -/
@[grind =] theorem mem_primFiltration_succ_iff (Δ : C →ₗ[K] C ⊗[K] C) (p : ℕ) (x : C) :
    x ∈ primFiltration Δ (p + 1) ↔ Δ x ∈ LinearMap.range
      (TensorProduct.map (primFiltration Δ p).subtype (primFiltration Δ p).subtype) := Iff.rfl

/-- The first step $F_1 C$ of Quillen's primitive filtration equals $\mathrm{Prim}(C)$. -/
@[simp, grind =]
theorem primFiltration_one (Δ : C →ₗ[K] C ⊗[K] C) : primFiltration Δ 1 = prim Δ := by
  have hzero : TensorProduct.map (⊥ : Submodule K C).subtype (⊥ : Submodule K C).subtype = 0 :=
    TensorProduct.ext' fun ⟨a, ha⟩ _ ↦ by rw [Submodule.mem_bot] at ha; subst ha; simp
  ext x; rw [mem_primFiltration_succ_iff, primFiltration_zero, hzero]; simp

/-- Quillen's primitive filtration $F_\bullet C$ is monotone: $F_p C \le F_q C$ for $p \le q$. -/
theorem primFiltration_mono (Δ : C →ₗ[K] C ⊗[K] C) : Monotone (primFiltration Δ) := by
  intro p q hpq
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
    cases q with
    | zero => omega
    | succ q =>
      refine Submodule.comap_mono fun _ ⟨t, ht⟩ ↦ ?_
      have hle := ih (Nat.le_of_succ_le_succ hpq)
      exact ⟨TensorProduct.map (Submodule.inclusion hle) (Submodule.inclusion hle) t, by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, Submodule.subtype_comp_inclusion,
          ht]⟩

private lemma iteratedComul_eq_zero_of_mem_primFiltration_self (Δ : C →ₗ[K] C ⊗[K] C) :
    ∀ (p : ℕ) {x : C}, x ∈ primFiltration Δ p → iteratedComul Δ p x = 0
  | 0, _, hx => by rw [primFiltration_zero, Submodule.mem_bot] at hx; simp [hx]
  | p + 1, _, ⟨t, ht⟩ => by
    rw [iteratedComul_succ, LinearMap.comp_apply, ← ht, ← LinearMap.comp_apply]
    have hcomp : (iteratedComul Δ p).rTensor C ∘ₗ
        TensorProduct.map (primFiltration Δ p).subtype (primFiltration Δ p).subtype = 0 :=
      TensorProduct.ext' fun ⟨a, ha⟩ _ ↦ by
        simp [iteratedComul_eq_zero_of_mem_primFiltration_self Δ p ha]
    rw [hcomp, LinearMap.zero_apply]

/-- For any $x \in F_p C$ and any $k \ge p$, the iterated coproduct $\Delta^{(k)}(x)$ vanishes. -/
theorem iteratedComul_eq_zero_of_mem_primFiltration (Δ : C →ₗ[K] C ⊗[K] C) {p k : ℕ}
    {x : C} (hx : x ∈ primFiltration Δ p) (hpk : p ≤ k) : iteratedComul Δ k x = 0 :=
  iteratedComul_eq_zero_of_mem_primFiltration_self Δ k (primFiltration_mono Δ hpk hx)

/-- A coalgebra $(C, \Delta)$ is connected (conilpotent) if $C = \bigcup_{p \ge 0} F_p C$. -/
def IsConnectedCoalgebra (Δ : C →ₗ[K] C ⊗[K] C) : Prop :=
  ∀ x : C, ∃ p : ℕ, x ∈ primFiltration Δ p

/-- Definitional unfolding of `InfinitesimalBialgebra.IsConnectedCoalgebra`. -/
theorem isConnectedCoalgebra_def (Δ : C →ₗ[K] C ⊗[K] C) :
    IsConnectedCoalgebra Δ = (∀ x : C, ∃ p : ℕ, x ∈ primFiltration Δ p) := rfl

/-- Characterization of `InfinitesimalBialgebra.IsConnectedCoalgebra` by filtration exhaustion. -/
@[grind =] theorem isConnectedCoalgebra_iff (Δ : C →ₗ[K] C ⊗[K] C) :
    IsConnectedCoalgebra Δ ↔ ∀ x : C, ∃ p : ℕ, x ∈ primFiltration Δ p := Iff.rfl

/-- If $(C, \Delta)$ is connected, the supremum of its primitive filtration equals $\top$. -/
theorem IsConnectedCoalgebra.iSup_primFiltration_eq_top {Δ : C →ₗ[K] C ⊗[K] C}
    (hconn : IsConnectedCoalgebra Δ) : (⨆ p : ℕ, primFiltration Δ p) = ⊤ :=
  eq_top_iff.2 fun x _ ↦ let ⟨p, hp⟩ := hconn x; Submodule.mem_iSup_of_mem p hp

/-- The zero coproduct $0 : C \to_K C \otimes_K C$ is connected since $F_1 C = C$. -/
theorem isConnectedCoalgebra_zero : IsConnectedCoalgebra (0 : C →ₗ[K] C ⊗[K] C) :=
  fun _ ↦ ⟨1, by simp⟩

end CoassociativeCoalgebrasAndFiltration

section IteratedTensorMaps

variable {K M N P : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

/-- Given a $K$-linear map $f : M \to_K N$ and $k \ge 0$, the $(k+1)$-fold tensor power map
$f^{\otimes (k+1)} : M^{\otimes (k+1)} \to_K N^{\otimes (k+1)}$. -/
def iteratedTensorMap (f : M →ₗ[K] N) : ∀ k : ℕ, IteratedTensor K M k →ₗ[K] IteratedTensor K N k
  | 0 => f
  | k + 1 => TensorProduct.map (iteratedTensorMap f k) f

/-- The $0$-th iterated tensor power `iteratedTensorMap f 0` of `f` is `f`. -/
@[simp, grind =] theorem iteratedTensorMap_zero (f : M →ₗ[K] N) : iteratedTensorMap f 0 = f := rfl

/-- Recursive step expressing `iteratedTensorMap f (k + 1)` as
`TensorProduct.map (iteratedTensorMap f k) f`. -/
@[simp, grind =] theorem iteratedTensorMap_succ (f : M →ₗ[K] N) (k : ℕ) :
    iteratedTensorMap f (k + 1) = TensorProduct.map (iteratedTensorMap f k) f := rfl

/-- The $(k+1)$-fold tensor power of the identity map is the identity map. -/
@[simp, grind =] theorem iteratedTensorMap_id (k : ℕ) :
    iteratedTensorMap (LinearMap.id : M →ₗ[K] M) k = LinearMap.id := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedTensorMap_succ, ih, TensorProduct.map_id]

/-- Functoriality of `InfinitesimalBialgebra.iteratedTensorMap` under composition of $K$-linear
maps. -/
theorem iteratedTensorMap_comp (g : N →ₗ[K] P) (f : M →ₗ[K] N) (k : ℕ) :
    iteratedTensorMap (g ∘ₗ f) k = iteratedTensorMap g k ∘ₗ iteratedTensorMap f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedTensorMap_succ, ih, TensorProduct.map_comp, iteratedTensorMap_succ,
      iteratedTensorMap_succ]

end IteratedTensorMaps

section IteratedMulAndConvolution

variable {K H : Type*} [CommRing K] [NonUnitalRing H] [Module K H]
  [IsScalarTower K H H] [SMulCommClass K H H]

variable (K H) in
/-- Iterated multiplication $\mu^{(k)} : H^{\otimes (k+1)} \to_K H$ on a nonunital $K$-algebra $H$.
-/
def iteratedMul : ∀ k : ℕ, IteratedTensor K H k →ₗ[K] H
  | 0 => LinearMap.id
  | k + 1 => LinearMap.mul' K H ∘ₗ (iteratedMul k).rTensor H

/-- The $0$-th iterated multiplication `iteratedMul K H 0` is `LinearMap.id`. -/
@[simp, grind =] theorem iteratedMul_zero : iteratedMul K H 0 = LinearMap.id := rfl

/-- Recursive step expressing `iteratedMul K H (k + 1)` as
`LinearMap.mul' K H ∘ₗ (iteratedMul K H k).rTensor H`. -/
@[simp, grind =] theorem iteratedMul_succ (k : ℕ) :
    iteratedMul K H (k + 1) = LinearMap.mul' K H ∘ₗ (iteratedMul K H k).rTensor H := rfl

/-- Binary convolution $f \star g = \mu \circ (f \otimes g) \circ \Delta$ on $\mathrm{End}_K(H)$.
-/
def convMul (Δ : H →ₗ[K] H ⊗[K] H) (f g : H →ₗ[K] H) : H →ₗ[K] H :=
  LinearMap.mul' K H ∘ₗ TensorProduct.map f g ∘ₗ Δ

/-- Definitional unfolding of `InfinitesimalBialgebra.convMul`. -/
theorem convMul_def (Δ : H →ₗ[K] H ⊗[K] H) (f g : H →ₗ[K] H) :
    convMul Δ f g = LinearMap.mul' K H ∘ₗ TensorProduct.map f g ∘ₗ Δ := rfl

/-- Evaluating the binary convolution `convMul Δ f g` at `x : H` applies multiplication to
`(f ⊗ g) (Δ x)`. -/
@[simp, grind =] theorem convMul_apply (Δ : H →ₗ[K] H ⊗[K] H) (f g : H →ₗ[K] H) (x : H) :
    convMul Δ f g x = LinearMap.mul' K H (TensorProduct.map f g (Δ x)) := rfl

/-- Binary convolution `convMul Δ` is additive in its first endomorphism argument. -/
theorem convMul_add_left (Δ : H →ₗ[K] H ⊗[K] H) (f₁ f₂ g : H →ₗ[K] H) :
    convMul Δ (f₁ + f₂) g = convMul Δ f₁ g + convMul Δ f₂ g :=
  LinearMap.ext fun _ ↦ by simp [convMul, TensorProduct.map_add_left]

/-- Binary convolution `convMul Δ` is additive in its second endomorphism argument. -/
theorem convMul_add_right (Δ : H →ₗ[K] H ⊗[K] H) (f g₁ g₂ : H →ₗ[K] H) :
    convMul Δ f (g₁ + g₂) = convMul Δ f g₁ + convMul Δ f g₂ :=
  LinearMap.ext fun _ ↦ by simp [convMul, TensorProduct.map_add_right]

/-- Right convolution $(f \star \mathrm{id}_H) = \mu \circ (f \otimes \mathrm{id}_H) \circ \Delta$
with $\mathrm{id}_H$. -/
def convMulRight (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) : H →ₗ[K] H :=
  LinearMap.mul' K H ∘ₗ f.rTensor H ∘ₗ Δ

/-- Definitional unfolding of `InfinitesimalBialgebra.convMulRight`. -/
theorem convMulRight_def (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) :
    convMulRight Δ f = LinearMap.mul' K H ∘ₗ f.rTensor H ∘ₗ Δ := rfl

/-- Evaluating right convolution `convMulRight Δ f` at `x : H` applies multiplication to
`f.rTensor H (Δ x)`. -/
@[simp, grind =] theorem convMulRight_apply (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) (x : H) :
    convMulRight Δ f x = LinearMap.mul' K H (f.rTensor H (Δ x)) := rfl

/-- Binary convolution with `LinearMap.id` on the right agrees with `convMulRight Δ f`. -/
theorem convMul_id_right (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) :
    convMul Δ f LinearMap.id = convMulRight Δ f := rfl

/-- Left convolution $(\mathrm{id}_H \star f) = \mu \circ (\mathrm{id}_H \otimes f) \circ \Delta$
with $\mathrm{id}_H$. -/
def convMulLeft (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) : H →ₗ[K] H :=
  LinearMap.mul' K H ∘ₗ f.lTensor H ∘ₗ Δ

/-- Definitional unfolding of `InfinitesimalBialgebra.convMulLeft`. -/
theorem convMulLeft_def (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) :
    convMulLeft Δ f = LinearMap.mul' K H ∘ₗ f.lTensor H ∘ₗ Δ := rfl

/-- Evaluating left convolution `convMulLeft Δ f` at `x : H` applies multiplication to
`f.lTensor H (Δ x)`. -/
@[simp, grind =] theorem convMulLeft_apply (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) (x : H) :
    convMulLeft Δ f x = LinearMap.mul' K H (f.lTensor H (Δ x)) := rfl

/-- Binary convolution with `LinearMap.id` on the left agrees with `convMulLeft Δ f`. -/
theorem convMul_id_left (Δ : H →ₗ[K] H ⊗[K] H) (f : H →ₗ[K] H) :
    convMul Δ LinearMap.id f = convMulLeft Δ f := rfl

/-- Right convolution `convMulRight Δ 0` with the zero map is `0`. -/
@[simp, grind =] theorem convMulRight_zero (Δ : H →ₗ[K] H ⊗[K] H) : convMulRight Δ 0 = 0 :=
  LinearMap.ext fun _ ↦ by simp

/-- Right convolution `convMulRight Δ` preserves addition of $K$-linear endomorphisms. -/
theorem convMulRight_add (Δ : H →ₗ[K] H ⊗[K] H) (f g : H →ₗ[K] H) :
    convMulRight Δ (f + g) = convMulRight Δ f + convMulRight Δ g :=
  LinearMap.ext fun _ ↦ by simp [LinearMap.rTensor_add]

/-- Right convolution `convMulRight Δ` commutes with $K$-scalar multiplication. -/
theorem convMulRight_smul (Δ : H →ₗ[K] H ⊗[K] H) (r : K) (f : H →ₗ[K] H) :
    convMulRight Δ (r • f) = r • convMulRight Δ f :=
  LinearMap.ext fun _ ↦ by simp [LinearMap.rTensor_smul]

/-- Right convolution `convMulRight Δ` distributes over finite sums of $K$-linear endomorphisms. -/
theorem convMulRight_sum {ι : Type*} (Δ : H →ₗ[K] H ⊗[K] H) (s : Finset ι)
    (f : ι → H →ₗ[K] H) :
    convMulRight Δ (∑ i ∈ s, f i) = ∑ i ∈ s, convMulRight Δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, convMulRight_add, ih, Finset.sum_insert ha]

/-- Left convolution `convMulLeft Δ 0` with the zero map is `0`. -/
@[simp, grind =] theorem convMulLeft_zero (Δ : H →ₗ[K] H ⊗[K] H) : convMulLeft Δ 0 = 0 :=
  LinearMap.ext fun _ ↦ by simp

/-- Left convolution `convMulLeft Δ` preserves addition of $K$-linear endomorphisms. -/
theorem convMulLeft_add (Δ : H →ₗ[K] H ⊗[K] H) (f g : H →ₗ[K] H) :
    convMulLeft Δ (f + g) = convMulLeft Δ f + convMulLeft Δ g :=
  LinearMap.ext fun _ ↦ by simp [LinearMap.lTensor_add]

/-- Left convolution `convMulLeft Δ` commutes with $K$-scalar multiplication. -/
theorem convMulLeft_smul (Δ : H →ₗ[K] H ⊗[K] H) (r : K) (f : H →ₗ[K] H) :
    convMulLeft Δ (r • f) = r • convMulLeft Δ f :=
  LinearMap.ext fun _ ↦ by simp [LinearMap.lTensor_smul]

/-- Right convolution of `LinearMap.mulLeft K a ∘ₗ g` factors out left multiplication by $a$. -/
theorem convMulRight_comp_mulLeft (Δ : H →ₗ[K] H ⊗[K] H) (a : H) (g : H →ₗ[K] H) (y : H) :
    convMulRight Δ (LinearMap.mulLeft K a ∘ₗ g) y = a * convMulRight Δ g y := by
  simp only [convMulRight_apply]
  refine TensorProduct.inductionOn (Δ y) (fun u v ↦ by simp [mul_assoc]) (fun u v hu hv ↦ ?_)
  rw [map_add, map_add, map_add, map_add, hu, hv, mul_add]

/-- Associativity identity $(g \otimes (f \star \mathrm{id}_H)) \circ \Delta =
(\mathrm{id}_H \otimes \mu) \circ \alpha_{K,H,H,H} \circ (((g \otimes f) \circ \Delta) \otimes
\mathrm{id}_H) \circ \Delta$ for a coassociative coproduct $\Delta$. -/
theorem IsCoassociativeComul.lTensor_mul'_assoc_rTensor_map {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (g f : H →ₗ[K] H) :
    (LinearMap.mul' K H).lTensor H ∘ₗ (TensorProduct.assoc K H H H).toLinearMap ∘ₗ
        (TensorProduct.map g f ∘ₗ Δ).rTensor H ∘ₗ Δ =
      TensorProduct.map g (convMulRight Δ f) ∘ₗ Δ := by
  have h1 : (TensorProduct.map g f ∘ₗ Δ).rTensor H =
      (TensorProduct.map g f).rTensor H ∘ₗ Δ.rTensor H := LinearMap.rTensor_comp H _ _
  have h2 : (LinearMap.mul' K H).lTensor H ∘ₗ (TensorProduct.assoc K H H H).toLinearMap ∘ₗ
      (TensorProduct.map g f).rTensor H =
        TensorProduct.map g (LinearMap.mul' K H ∘ₗ f.rTensor H) ∘ₗ
          (TensorProduct.assoc K H H H).toLinearMap :=
    TensorProduct.ext_threefold fun _ _ _ ↦ rfl
  have h3 : TensorProduct.map g (LinearMap.mul' K H ∘ₗ f.rTensor H) ∘ₗ Δ.lTensor H =
      TensorProduct.map g (convMulRight Δ f) := TensorProduct.ext' fun _ _ ↦ rfl
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun h2 (Δ.rTensor H (Δ x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΔ.apply x] at hx
  simp only [LinearMap.comp_apply, LinearMap.congr_fun h1, ← LinearMap.congr_fun h3 (Δ x),
    LinearEquiv.coe_toLinearMap]
  exact hx

/-- Binary convolution associativity $(f \star g) \star h = f \star (g \star h)$ on
$\mathrm{End}_K(H)$ when $\Delta$ is coassociative. -/
theorem IsCoassociativeComul.convMul_assoc {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (f g h : H →ₗ[K] H) :
    convMul Δ (convMul Δ f g) h = convMul Δ f (convMul Δ g h) := by
  have h1 : TensorProduct.map (convMul Δ f g) h =
      (LinearMap.mul' K H).rTensor H ∘ₗ (TensorProduct.map f g).rTensor H ∘ₗ
        h.lTensor (H ⊗[K] H) ∘ₗ Δ.rTensor H :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have h2 : TensorProduct.map f (convMul Δ g h) =
      (LinearMap.mul' K H).lTensor H ∘ₗ (TensorProduct.map g h).lTensor H ∘ₗ
        f.rTensor (H ⊗[K] H) ∘ₗ Δ.lTensor H :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hassoc :
      LinearMap.mul' K H ∘ₗ (LinearMap.mul' K H).rTensor H ∘ₗ
          (TensorProduct.map f g).rTensor H ∘ₗ h.lTensor (H ⊗[K] H) =
        LinearMap.mul' K H ∘ₗ (LinearMap.mul' K H).lTensor H ∘ₗ
          (TensorProduct.map g h).lTensor H ∘ₗ f.rTensor (H ⊗[K] H) ∘ₗ
          (TensorProduct.assoc K H H H).toLinearMap :=
    TensorProduct.ext_threefold fun a b c ↦ by simp [mul_assoc]
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun hassoc (Δ.rTensor H (Δ x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΔ.apply x] at hx
  rw [convMul_apply, convMul_apply, LinearMap.congr_fun h1 (Δ x), LinearMap.congr_fun h2 (Δ x)]
  simpa only [LinearMap.comp_apply] using hx

/-- For a coassociative coproduct $\Delta$, right and left convolution with $\mathrm{id}_H$
commute on $\mathrm{End}_K(H)$. -/
theorem IsCoassociativeComul.convMulRight_convMulLeft {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (f : H →ₗ[K] H) :
    convMulRight Δ (convMulLeft Δ f) = convMulLeft Δ (convMulRight Δ f) := by
  rw [← convMul_id_right, ← convMul_id_left, hΔ.convMul_assoc, convMul_id_left, convMul_id_right]

/-- The $0$-indexed convolution power $\Psi_k = \mu^{(k)} \circ \Delta^{(k)} : H \to_K H$ of
$\mathrm{id}_H$ in $\mathrm{End}_K(H)$. -/
def iteratedMulComul (Δ : H →ₗ[K] H ⊗[K] H) (k : ℕ) : H →ₗ[K] H :=
  iteratedMul K H k ∘ₗ iteratedComul Δ k

/-- Definitional unfolding of `InfinitesimalBialgebra.iteratedMulComul`. -/
theorem iteratedMulComul_def (Δ : H →ₗ[K] H ⊗[K] H) (k : ℕ) :
    iteratedMulComul Δ k = iteratedMul K H k ∘ₗ iteratedComul Δ k := rfl

/-- Evaluating `iteratedMulComul Δ k` at `x : H` applies `iteratedMul K H k` to
`iteratedComul Δ k x`. -/
@[simp, grind =] theorem iteratedMulComul_apply (Δ : H →ₗ[K] H ⊗[K] H) (k : ℕ) (x : H) :
    iteratedMulComul Δ k x = iteratedMul K H k (iteratedComul Δ k x) := rfl

/-- At index `0`, `iteratedMulComul Δ 0` equals `LinearMap.id`. -/
@[simp, grind =] theorem iteratedMulComul_zero (Δ : H →ₗ[K] H ⊗[K] H) :
    iteratedMulComul Δ 0 = LinearMap.id := rfl

/-- At $k = 1$, `iteratedMulComul Δ 1` equals the composite $\mu \circ \Delta$. -/
theorem iteratedMulComul_one (Δ : H →ₗ[K] H ⊗[K] H) :
    iteratedMulComul Δ 1 = LinearMap.mul' K H ∘ₗ Δ :=
  LinearMap.ext fun _ ↦ by simp [LinearMap.rTensor_id]

/-- Recurrence $\Psi_{k+1} = \Psi_k \star \mathrm{id}_H$ expressing `iteratedMulComul Δ (k + 1)`
via `convMulRight`. -/
theorem iteratedMulComul_succ (Δ : H →ₗ[K] H ⊗[K] H) (k : ℕ) :
    iteratedMulComul Δ (k + 1) = convMulRight Δ (iteratedMulComul Δ k) :=
  LinearMap.ext fun _ ↦ by simp [iteratedMulComul_def, LinearMap.rTensor_comp]

/-- When $\Delta$ is coassociative, $\Psi_{k+1} = \mathrm{id}_H \star \Psi_k$ equals left
convolution of $\Psi_k$ with $\mathrm{id}_H$. -/
theorem IsCoassociativeComul.iteratedMulComul_succ_eq_convMulLeft {Δ : H →ₗ[K] H ⊗[K] H}
    (hΔ : IsCoassociativeComul Δ) (k : ℕ) :
    iteratedMulComul Δ (k + 1) = convMulLeft Δ (iteratedMulComul Δ k) := by
  induction k with
  | zero => exact LinearMap.ext fun _ ↦ by simp [iteratedMulComul_one]
  | succ k ih =>
    conv_lhs => rw [iteratedMulComul_succ Δ (k + 1), ih]
    rw [hΔ.convMulRight_convMulLeft, ← iteratedMulComul_succ Δ k]

/-- On $F_p H$, the $0$-indexed convolution power $\Psi_k = \mu^{(k)} \circ \Delta^{(k)}$ vanishes
for all $k \ge p$. -/
theorem iteratedMulComul_eq_zero_of_mem_primFiltration (Δ : H →ₗ[K] H ⊗[K] H) {p k : ℕ}
    {x : H} (hx : x ∈ primFiltration Δ p) (hpk : p ≤ k) : iteratedMulComul Δ k x = 0 := by
  rw [iteratedMulComul_apply, iteratedComul_eq_zero_of_mem_primFiltration Δ hx hpk, map_zero]

end IteratedMulAndConvolution

section NonUnitalInfinitesimalBialgebras

variable {K H : Type*} [CommRing K] [NonUnitalRing H] [Module K H]
  [IsScalarTower K H H] [SMulCommClass K H H]

private lemma mul_mem_primFiltration_of_step {Δ : H →ₗ[K] H ⊗[K] H} {c : K}
    (hstep : ∀ x y : H, Δ (x * y) = (LinearMap.mulLeft K x).rTensor H (Δ y) +
      (LinearMap.mulRight K y).lTensor H (Δ x) + c • (x ⊗ₜ[K] y)) :
    ∀ {p q : ℕ} {x y : H},
      x ∈ primFiltration Δ p → y ∈ primFiltration Δ q → x * y ∈ primFiltration Δ (p + q) := by
  intro p q
  induction n : p + q using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    intro x y hx hy
    subst n
    rcases p with _ | p
    · rw [primFiltration_zero, Submodule.mem_bot] at hx; subst hx; simp
    · rcases q with _ | q
      · rw [primFiltration_zero, Submodule.mem_bot] at hy; subst hy; simp
      · have heq : p + 1 + (q + 1) = (p + q + 1) + 1 := by omega
        rw [heq, mem_primFiltration_succ_iff, hstep]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.smul_mem _ c ?_)
        · rcases hy with ⟨ty, hty⟩
          rw [← hty]
          exact TensorProduct.inductionOn ty
            (fun a b ↦ ⟨⟨x * a.val, primFiltration_mono Δ (by omega)
              (ih (p + 1 + q) (by omega) rfl hx a.property)⟩ ⊗ₜ[K]
              ⟨b.val, primFiltration_mono Δ (by omega) b.property⟩, rfl⟩)
            (fun u v hu hv ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ hu hv)
        · rcases hx with ⟨tx, htx⟩
          rw [← htx]
          exact TensorProduct.inductionOn tx
            (fun a b ↦ ⟨⟨a.val, primFiltration_mono Δ (by omega) a.property⟩ ⊗ₜ[K]
              ⟨b.val * y, primFiltration_mono Δ (by omega)
                (ih (p + (q + 1)) (by omega) rfl b.property hy)⟩, rfl⟩)
            (fun u v hu hv ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ hu hv)
        · exact ⟨⟨x, primFiltration_mono Δ (by omega) hx⟩ ⊗ₜ[K]
            ⟨y, primFiltration_mono Δ (by omega) hy⟩, rfl⟩

/-- A nonunital $K$-algebra $H$ with $\Delta : H \to_K H \otimes_K H$ is a Joni–Rota infinitesimal
bialgebra if $\Delta$ is coassociative and satisfies the derivation law
$\Delta(a \cdot b) = (L_a \otimes \mathrm{id}_H)(\Delta b) +
(\mathrm{id}_H \otimes R_b)(\Delta a)$. -/
def IsJoniRotaInfinitesimalBialgebra (Δ : H →ₗ[K] H ⊗[K] H) : Prop :=
  IsCoassociativeComul Δ ∧ ∀ a b : H, Δ (a * b) =
    (LinearMap.mulLeft K a).rTensor H (Δ b) + (LinearMap.mulRight K b).lTensor H (Δ a)

/-- Equational characterization of `InfinitesimalBialgebra.IsJoniRotaInfinitesimalBialgebra`. -/
@[grind =] theorem isJoniRotaInfinitesimalBialgebra_iff (Δ : H →ₗ[K] H ⊗[K] H) :
    IsJoniRotaInfinitesimalBialgebra Δ ↔ IsCoassociativeComul Δ ∧ ∀ a b : H, Δ (a * b) =
      (LinearMap.mulLeft K a).rTensor H (Δ b) +
        (LinearMap.mulRight K b).lTensor H (Δ a) := Iff.rfl

/-- The coproduct of a Joni–Rota infinitesimal bialgebra is coassociative. -/
theorem IsJoniRotaInfinitesimalBialgebra.isCoassociativeComul {Δ : H →ₗ[K] H ⊗[K] H} :
    IsJoniRotaInfinitesimalBialgebra Δ → IsCoassociativeComul Δ | ⟨hc, _⟩ => hc

/-- Derivation coproduct formula for $\Delta(a \cdot b)$ in a Joni–Rota infinitesimal bialgebra. -/
theorem IsJoniRotaInfinitesimalBialgebra.comul_mul {Δ : H →ₗ[K] H ⊗[K] H} :
    IsJoniRotaInfinitesimalBialgebra Δ → ∀ a b : H, Δ (a * b) =
      (LinearMap.mulLeft K a).rTensor H (Δ b) + (LinearMap.mulRight K b).lTensor H (Δ a)
  | ⟨_, hm⟩ => hm

/-- In any Joni–Rota infinitesimal bialgebra, $F_p H \cdot F_q H \subseteq F_{p+q} H$. -/
theorem IsJoniRotaInfinitesimalBialgebra.mul_mem_primFiltration {Δ : H →ₗ[K] H ⊗[K] H}
    (h : IsJoniRotaInfinitesimalBialgebra Δ) {p q : ℕ} {x y : H}
    (hx : x ∈ primFiltration Δ p) (hy : y ∈ primFiltration Δ q) :
    x * y ∈ primFiltration Δ (p + q) :=
  mul_mem_primFiltration_of_step (c := 0) (fun a b ↦ by simp [h.comul_mul a b]) hx hy

variable (K) in
/-- Principal derivation coproduct $\Delta_e(a) = (a \cdot e) \otimes_K e - e \otimes_K (e \cdot a)$
determined by an element $e \in H$. -/
def principalJoniRotaComul (e : H) : H →ₗ[K] H ⊗[K] H :=
  (TensorProduct.mk K H H).flip e ∘ₗ LinearMap.mulRight K e -
    TensorProduct.mk K H H e ∘ₗ LinearMap.mulLeft K e

/-- Definitional unfolding of `InfinitesimalBialgebra.principalJoniRotaComul`. -/
theorem principalJoniRotaComul_def (e : H) :
    principalJoniRotaComul K e =
      (TensorProduct.mk K H H).flip e ∘ₗ LinearMap.mulRight K e -
        TensorProduct.mk K H H e ∘ₗ LinearMap.mulLeft K e := rfl

/-- Evaluating `principalJoniRotaComul K e` at `a : H` gives
`(a * e) ⊗ₜ[K] e - e ⊗ₜ[K] (e * a)`. -/
@[simp, grind =] theorem principalJoniRotaComul_apply (e a : H) :
    principalJoniRotaComul K e a = (a * e) ⊗ₜ[K] e - e ⊗ₜ[K] (e * a) := rfl

/-- For any square-zero element $e \in H$ ($e \cdot e = 0$), the principal derivation coproduct
`InfinitesimalBialgebra.principalJoniRotaComul` defines a Joni–Rota infinitesimal bialgebra
structure on $H$. -/
theorem isJoniRotaInfinitesimalBialgebra_principalJoniRotaComul {e : H} (he : e * e = 0) :
    IsJoniRotaInfinitesimalBialgebra (principalJoniRotaComul K e) := by
  refine ⟨LinearMap.ext fun a ↦ ?_, fun a b ↦ ?_⟩
  · have hea : e * (e * a) = 0 := by rw [← mul_assoc, he, zero_mul]
    have hae : a * e * e = 0 := by rw [mul_assoc, he, mul_zero]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, principalJoniRotaComul_apply,
      map_sub,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hae, hea, he, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, zero_sub, sub_zero, TensorProduct.neg_tmul, map_neg,
      TensorProduct.assoc_tmul, mul_assoc e a e]
  · simp only [principalJoniRotaComul_apply, map_sub, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
    abel

/-- For any square-zero element $e \in H$ ($e \cdot e = 0$), the third primitive filtration step
$F_3 H$ of `InfinitesimalBialgebra.principalJoniRotaComul` equals $\top$. -/
theorem primFiltration_principalJoniRotaComul_three_eq_top {e : H} (he : e * e = 0) :
    primFiltration (principalJoniRotaComul K e) 3 = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  have he1 : e ∈ primFiltration (principalJoniRotaComul K e) 1 := by
    simp [primFiltration_one, principalJoniRotaComul_apply, he]
  have he2 : e ∈ primFiltration (principalJoniRotaComul K e) 2 :=
    primFiltration_mono _ (by decide) he1
  have heae1 : e * a * e ∈ primFiltration (principalJoniRotaComul K e) 1 := by
    have hL : e * (e * a * e) = 0 := by rw [mul_assoc e a e, ← mul_assoc e e, he, zero_mul]
    have hR : e * a * e * e = 0 := by rw [mul_assoc (e * a) e e, he, mul_zero]
    simp [primFiltration_one, principalJoniRotaComul_apply, hL, hR]
  have hae2 : a * e ∈ primFiltration (principalJoniRotaComul K e) 2 :=
    ⟨-⟨e, he1⟩ ⊗ₜ[K] ⟨e * a * e, heae1⟩, by
      have hae : a * e * e = 0 := by rw [mul_assoc, he, mul_zero]
      simp [principalJoniRotaComul_apply, hae, mul_assoc e a e]⟩
  have hea2 : e * a ∈ primFiltration (principalJoniRotaComul K e) 2 :=
    ⟨⟨e * a * e, heae1⟩ ⊗ₜ[K] ⟨e, he1⟩, by
      have hea : e * (e * a) = 0 := by rw [← mul_assoc, he, zero_mul]
      simp [principalJoniRotaComul_apply, hea]⟩
  exact ⟨⟨a * e, hae2⟩ ⊗ₜ[K] ⟨e, he2⟩ - ⟨e, he2⟩ ⊗ₜ[K] ⟨e * a, hea2⟩,
    by simp [principalJoniRotaComul_apply]⟩

/-- For any square-zero element $e \in H$ ($e \cdot e = 0$), the principal derivation coproduct
`InfinitesimalBialgebra.principalJoniRotaComul` is connected. -/
theorem isConnectedCoalgebra_principalJoniRotaComul {e : H} (he : e * e = 0) :
    IsConnectedCoalgebra (principalJoniRotaComul K e) := fun _ ↦
  ⟨3, (primFiltration_principalJoniRotaComul_three_eq_top (K := K) he).symm ▸ Submodule.mem_top⟩

/-- A nonunital $K$-algebra $H$ with $\Delta : H \to_K H \otimes_K H$ is a Loday–Ronco nonunital
infinitesimal bialgebra if $\Delta$ is coassociative and
$\Delta(x \cdot y) = (L_x \otimes \mathrm{id}_H)(\Delta y) +
(\mathrm{id}_H \otimes R_y)(\Delta x) + x \otimes_K y$. -/
def IsNonUnitalInfinitesimalBialgebra (Δ : H →ₗ[K] H ⊗[K] H) : Prop :=
  IsCoassociativeComul Δ ∧ ∀ x y : H, Δ (x * y) =
    (LinearMap.mulLeft K x).rTensor H (Δ y) + (LinearMap.mulRight K y).lTensor H (Δ x) + x ⊗ₜ[K] y

/-- Equational characterization of `InfinitesimalBialgebra.IsNonUnitalInfinitesimalBialgebra`. -/
@[grind =] theorem isNonUnitalInfinitesimalBialgebra_iff (Δ : H →ₗ[K] H ⊗[K] H) :
    IsNonUnitalInfinitesimalBialgebra Δ ↔ IsCoassociativeComul Δ ∧ ∀ x y : H, Δ (x * y) =
      (LinearMap.mulLeft K x).rTensor H (Δ y) + (LinearMap.mulRight K y).lTensor H (Δ x) +
        x ⊗ₜ[K] y := Iff.rfl

/-- The coproduct of a Loday–Ronco nonunital infinitesimal bialgebra is coassociative. -/
theorem IsNonUnitalInfinitesimalBialgebra.isCoassociativeComul {Δ : H →ₗ[K] H ⊗[K] H} :
    IsNonUnitalInfinitesimalBialgebra Δ → IsCoassociativeComul Δ | ⟨hc, _⟩ => hc

/-- Unital-defect coproduct formula for $\Delta(x \cdot y)$ in a Loday–Ronco nonunital
infinitesimal bialgebra. -/
theorem IsNonUnitalInfinitesimalBialgebra.comul_mul {Δ : H →ₗ[K] H ⊗[K] H} :
    IsNonUnitalInfinitesimalBialgebra Δ → ∀ x y : H, Δ (x * y) =
      (LinearMap.mulLeft K x).rTensor H (Δ y) + (LinearMap.mulRight K y).lTensor H (Δ x) +
        x ⊗ₜ[K] y
  | ⟨_, hm⟩ => hm

/-- For primitive elements $x, y \in \mathrm{Prim}(H)$ in a nonunital infinitesimal bialgebra,
$\Delta(x \cdot y) = x \otimes y$. -/
theorem IsNonUnitalInfinitesimalBialgebra.comul_mul_of_mem_prim {Δ : H →ₗ[K] H ⊗[K] H}
    (h : IsNonUnitalInfinitesimalBialgebra Δ) {x y : H} (hx : x ∈ prim Δ) (hy : y ∈ prim Δ) :
    Δ (x * y) = x ⊗ₜ[K] y := by
  rw [h.comul_mul, (mem_prim_iff Δ x).1 hx, (mem_prim_iff Δ y).1 hy, map_zero, map_zero,
    add_zero, zero_add]

/-- In any nonunital infinitesimal bialgebra, $F_p H \cdot F_q H \subseteq F_{p+q} H$. -/
theorem IsNonUnitalInfinitesimalBialgebra.mul_mem_primFiltration {Δ : H →ₗ[K] H ⊗[K] H}
    (h : IsNonUnitalInfinitesimalBialgebra Δ) {p q : ℕ} {x y : H}
    (hx : x ∈ primFiltration Δ p) (hy : y ∈ primFiltration Δ q) :
    x * y ∈ primFiltration Δ (p + q) :=
  mul_mem_primFiltration_of_step (c := 1) (fun a b ↦ by simp [h.comul_mul a b]) hx hy

end NonUnitalInfinitesimalBialgebras

section UnitalInfinitesimalBialgebras

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- In any unital Joni–Rota infinitesimal bialgebra, $\Delta(1) = 0$. -/
theorem IsJoniRotaInfinitesimalBialgebra.map_one_eq_zero {Δ : A →ₗ[K] A ⊗[K] A}
    (h : IsJoniRotaInfinitesimalBialgebra Δ) : Δ 1 = 0 := by
  have h1 := h.comul_mul 1 1
  have hL : LinearMap.mulLeft K (1 : A) = LinearMap.id := LinearMap.ext one_mul
  have hR : LinearMap.mulRight K (1 : A) = LinearMap.id := LinearMap.ext mul_one
  simp only [mul_one, hL, hR, LinearMap.rTensor_id, LinearMap.lTensor_id, LinearMap.id_apply] at h1
  exact add_left_cancel (h1.symm.trans (add_zero (Δ 1)).symm)

/-- In a unital Joni–Rota infinitesimal bialgebra, $1 \in \mathrm{Prim}(A)$. -/
theorem IsJoniRotaInfinitesimalBialgebra.one_mem_prim {Δ : A →ₗ[K] A ⊗[K] A}
    (h : IsJoniRotaInfinitesimalBialgebra Δ) : (1 : A) ∈ prim Δ :=
  (mem_prim_iff Δ 1).2 h.map_one_eq_zero

/-- In any unital Loday–Ronco nonunital infinitesimal bialgebra, $\Delta(1) = -(1 \otimes 1)$. -/
theorem IsNonUnitalInfinitesimalBialgebra.map_one {Δ : A →ₗ[K] A ⊗[K] A}
    (h : IsNonUnitalInfinitesimalBialgebra Δ) : Δ 1 = -(1 ⊗ₜ[K] 1) := by
  have h1 := h.comul_mul 1 1
  have hL : LinearMap.mulLeft K (1 : A) = LinearMap.id := LinearMap.ext one_mul
  have hR : LinearMap.mulRight K (1 : A) = LinearMap.id := LinearMap.ext mul_one
  simp only [mul_one, hL, hR, LinearMap.rTensor_id, LinearMap.lTensor_id, LinearMap.id_apply] at h1
  exact eq_neg_of_add_eq_zero_left
    (add_left_cancel ((add_assoc (Δ 1) (Δ 1) _).symm.trans (h1.symm.trans (add_zero (Δ 1)).symm)))

/-- A unital associative $K$-algebra $A$ with $\Delta_+ : A \to_K A \otimes_K A$ is a Loday–Ronco
unital infinitesimal bialgebra if $\Delta_+$ is coassociative, $\Delta_+(1) = 1 \otimes_K 1$, and
$\Delta_+(a \cdot b) = (L_a \otimes \mathrm{id}_A)(\Delta_+ b) +
(\mathrm{id}_A \otimes R_b)(\Delta_+ a) - a \otimes_K b$. -/
def IsUnitalInfinitesimalBialgebra (Δplus : A →ₗ[K] A ⊗[K] A) : Prop :=
  IsCoassociativeComul Δplus ∧ Δplus 1 = 1 ⊗ₜ[K] 1 ∧ ∀ a b : A, Δplus (a * b) =
    (LinearMap.mulLeft K a).rTensor A (Δplus b) +
      (LinearMap.mulRight K b).lTensor A (Δplus a) - a ⊗ₜ[K] b

/-- Equational characterization of `InfinitesimalBialgebra.IsUnitalInfinitesimalBialgebra`. -/
@[grind =] theorem isUnitalInfinitesimalBialgebra_iff (Δplus : A →ₗ[K] A ⊗[K] A) :
    IsUnitalInfinitesimalBialgebra Δplus ↔ IsCoassociativeComul Δplus ∧ Δplus 1 = 1 ⊗ₜ[K] 1 ∧
      ∀ a b : A, Δplus (a * b) = (LinearMap.mulLeft K a).rTensor A (Δplus b) +
        (LinearMap.mulRight K b).lTensor A (Δplus a) - a ⊗ₜ[K] b := Iff.rfl

/-- The coproduct of a Loday–Ronco unital infinitesimal bialgebra is coassociative. -/
theorem IsUnitalInfinitesimalBialgebra.isCoassociativeComul {Δplus : A →ₗ[K] A ⊗[K] A} :
    IsUnitalInfinitesimalBialgebra Δplus → IsCoassociativeComul Δplus | ⟨hc, _, _⟩ => hc

/-- In a Loday–Ronco unital infinitesimal bialgebra $(A, \Delta_+)$ over $K$, the coproduct sends
the multiplicative identity $1 \in A$ to $1 \otimes_K 1$. -/
theorem IsUnitalInfinitesimalBialgebra.map_one {Δplus : A →ₗ[K] A ⊗[K] A} :
    IsUnitalInfinitesimalBialgebra Δplus → Δplus 1 = 1 ⊗ₜ[K] 1 | ⟨_, h1, _⟩ => h1

/-- Compatibility formula for $\Delta_+(a \cdot b)$ in a Loday–Ronco unital infinitesimal
bialgebra. -/
theorem IsUnitalInfinitesimalBialgebra.comul_mul {Δplus : A →ₗ[K] A ⊗[K] A} :
    IsUnitalInfinitesimalBialgebra Δplus → ∀ a b : A, Δplus (a * b) =
      (LinearMap.mulLeft K a).rTensor A (Δplus b) +
        (LinearMap.mulRight K b).lTensor A (Δplus a) - a ⊗ₜ[K] b
  | ⟨_, _, hm⟩ => hm

/-- On a unital associative $K$-algebra $A$, $-\Delta_+$ satisfies the Loday–Ronco nonunital
infinitesimal bialgebra law if and only if $\Delta_+$ satisfies the Loday–Ronco unital
infinitesimal bialgebra law. -/
theorem isNonUnitalInfinitesimalBialgebra_neg_iff (Δplus : A →ₗ[K] A ⊗[K] A) :
    IsNonUnitalInfinitesimalBialgebra (-Δplus) ↔ IsUnitalInfinitesimalBialgebra Δplus := by
  refine ⟨fun h ↦ ⟨(isCoassociativeComul_neg_iff Δplus).1 h.isCoassociativeComul,
      by simpa using congr_arg Neg.neg h.map_one, fun a b ↦ ?_⟩,
    fun h ↦ ⟨(isCoassociativeComul_neg_iff Δplus).2 h.isCoassociativeComul, fun a b ↦ ?_⟩⟩
  · have hab := congr_arg Neg.neg (h.comul_mul a b)
    simp only [LinearMap.neg_apply, map_neg, neg_add, neg_neg] at hab; rw [hab]; abel
  · simp only [LinearMap.neg_apply, h.comul_mul a b, map_neg]; abel

end UnitalInfinitesimalBialgebras

section Witnesses

section Positive

variable (K : Type*) [CommRing K]

/-- On the $2 \times 2$ matrix algebra $M_2(K)$, the principal derivation coproduct of the
strictly upper-triangular elementary matrix $E_{0,1}$ is a Joni–Rota infinitesimal bialgebra. -/
theorem isJoniRotaInfinitesimalBialgebra_matrixSingle :
    IsJoniRotaInfinitesimalBialgebra
      (principalJoniRotaComul K (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K))) :=
  isJoniRotaInfinitesimalBialgebra_principalJoniRotaComul (by simp)

/-- On the $2 \times 2$ matrix algebra $M_2(K)$, the principal derivation coproduct of $E_{0,1}$
is connected. -/
theorem isConnectedCoalgebra_matrixSingle :
    IsConnectedCoalgebra
      (principalJoniRotaComul K (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K))) :=
  isConnectedCoalgebra_principalJoniRotaComul (by simp)

/-- On any associative unital $K$-algebra $A$, the left-unit insertion map
$\Delta_+(a) = 1_A \otimes_K a$ is coassociative. -/
theorem isCoassociativeComul_mk_one (A : Type*) [Ring A] [Algebra K A] :
    IsCoassociativeComul (TensorProduct.mk K A A 1) :=
  LinearMap.ext fun _ ↦ rfl

/-- On any associative unital $K$-algebra $A$, the left-unit insertion map
$\Delta_+(a) = 1_A \otimes_K a$ defines a Loday–Ronco unital infinitesimal bialgebra. -/
theorem isUnitalInfinitesimalBialgebra_mk_one (A : Type*) [Ring A] [Algebra K A] :
    IsUnitalInfinitesimalBialgebra (TensorProduct.mk K A A 1) :=
  ⟨isCoassociativeComul_mk_one K A, rfl, fun _ _ ↦ by
    simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]⟩

/-- On any associative unital $K$-algebra $A$, $-\Delta_+$ for $\Delta_+(a) = 1_A \otimes_K a$
defines a Loday–Ronco nonunital infinitesimal bialgebra. -/
theorem isNonUnitalInfinitesimalBialgebra_neg_mk_one (A : Type*) [Ring A] [Algebra K A] :
    IsNonUnitalInfinitesimalBialgebra (-TensorProduct.mk K A A 1) :=
  (isNonUnitalInfinitesimalBialgebra_neg_iff (TensorProduct.mk K A A 1)).mpr
    (isUnitalInfinitesimalBialgebra_mk_one K A)

/-- On the noncommutative $2 \times 2$ matrix algebra $M_2(K)$, the left-unit insertion map
$\Delta_+(a) = 1 \otimes_K a$ defines a Loday–Ronco unital infinitesimal bialgebra. -/
theorem isUnitalInfinitesimalBialgebra_matrix_mk_one :
    IsUnitalInfinitesimalBialgebra
      (TensorProduct.mk K (Matrix (Fin 2) (Fin 2) K) (Matrix (Fin 2) (Fin 2) K) 1) :=
  isUnitalInfinitesimalBialgebra_mk_one K (Matrix (Fin 2) (Fin 2) K)

end Positive

section Nontrivial

variable (K : Type*) [CommRing K] [Nontrivial K]

/-- Over any nontrivial commutative ring $K$, the principal derivation coproduct of $E_{0,1}$ on
$M_2(K)$ is nonzero. -/
theorem principalJoniRotaComul_matrixSingle_ne_zero :
    principalJoniRotaComul K (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K)) ≠ 0 := fun h ↦ by
  let ev : Matrix (Fin 2) (Fin 2) K →ₗ[K] K :=
    LinearMap.proj (0 : Fin 2) ∘ₗ Matrix.diagLinearMap (Fin 2) K K ∘ₗ
      LinearMap.mulRight K (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : K))
  have h1 := congr_arg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map ev ev)
    (LinearMap.congr_fun h (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : K)))
  simp [principalJoniRotaComul_apply, ev] at h1

/-- Over any nontrivial commutative ring $K$, there exists a non-coassociative linear map on
$K \times K$. -/
theorem not_isCoassociativeComul_fst_smulRight :
    ¬ IsCoassociativeComul ((LinearMap.fst K K K).smulRight ((1, 0) ⊗ₜ[K] (0, 1))) := fun h ↦ by
  let f : (K × K) ⊗[K] ((K × K) ⊗[K] (K × K)) →ₗ[K] K :=
    TensorProduct.lift ((LinearMap.fst K K K).smulRight
      (TensorProduct.lift ((LinearMap.snd K K K).smulRight (LinearMap.snd K K K))))
  simpa [f] using congr_arg f (LinearMap.congr_fun h (1, 0))

/-- Over any nontrivial commutative ring $K$, the left-unit insertion map $a \mapsto 1 \otimes_K a$
on $K$ is not connected. -/
theorem not_isConnectedCoalgebra_mk_one : ¬ IsConnectedCoalgebra (TensorProduct.mk K K K 1) := by
  have h1 (k : ℕ) : iteratedMulComul (TensorProduct.mk K K K 1) k (1 : K) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [iteratedMulComul_succ, convMulRight_apply, ih]
  rintro hconn
  rcases hconn 1 with ⟨p, hp⟩
  exact one_ne_zero (h1 p ▸
    iteratedMulComul_eq_zero_of_mem_primFiltration (TensorProduct.mk K K K 1) hp le_rfl)

private lemma matrix_one_tmul_one_ne_zero :
    ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₜ[K] (1 : Matrix (Fin 2) (Fin 2) K)) ≠ 0 := fun h ↦ by
  let ev := LinearMap.proj (R := K) (0 : Fin 2) ∘ₗ Matrix.diagLinearMap (Fin 2) K K
  simpa [ev] using congr_arg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map ev ev) h

/-- Over any nontrivial commutative ring $K$, the left-unit insertion map on $M_2(K)$ is not a
Joni–Rota infinitesimal bialgebra because $\Delta_+(1) = 1 \otimes 1 \neq 0$. -/
theorem not_isJoniRotaInfinitesimalBialgebra_mk_one :
    ¬ IsJoniRotaInfinitesimalBialgebra
      (TensorProduct.mk K (Matrix (Fin 2) (Fin 2) K) (Matrix (Fin 2) (Fin 2) K) 1) :=
  fun h ↦ matrix_one_tmul_one_ne_zero K h.map_one_eq_zero

/-- Over any nontrivial commutative ring $K$, the zero coproduct on $K$ is not a Loday–Ronco
nonunital infinitesimal bialgebra. -/
theorem not_isNonUnitalInfinitesimalBialgebra_zero :
    ¬ IsNonUnitalInfinitesimalBialgebra (0 : K →ₗ[K] K ⊗[K] K) := fun h ↦ by
  simpa using (congr_arg (TensorProduct.lid K K).toLinearMap (h.comul_mul 1 1)).symm

/-- Over any nontrivial commutative ring $K$, the zero coproduct on $K$ is not a Loday–Ronco
unital infinitesimal bialgebra. -/
theorem not_isUnitalInfinitesimalBialgebra_zero :
    ¬ IsUnitalInfinitesimalBialgebra (0 : K →ₗ[K] K ⊗[K] K) := fun h ↦ by
  simpa using (congr_arg (TensorProduct.lid K K).toLinearMap h.map_one).symm

/-- Over any nontrivial commutative ring $K$, the noncommutative matrix algebra $M_2(K)$ is
nontrivial and carries a nonzero Loday–Ronco unital infinitesimal bialgebra coproduct
$\Delta_+(a) = 1 \otimes_K a$. -/
theorem exists_nontrivial_noncomm_unitalInfinitesimalBialgebra :
    ∃ (_ : Nontrivial (Matrix (Fin 2) (Fin 2) K))
      (_ : ∃ a b : Matrix (Fin 2) (Fin 2) K, a * b ≠ b * a)
      (Δplus : Matrix (Fin 2) (Fin 2) K →ₗ[K]
        Matrix (Fin 2) (Fin 2) K ⊗[K] Matrix (Fin 2) (Fin 2) K)
      (_ : Δplus ≠ 0), IsUnitalInfinitesimalBialgebra Δplus :=
  ⟨inferInstance, ⟨Matrix.single 0 1 1, Matrix.single 1 0 1,
      fun h ↦ by simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) h⟩,
    TensorProduct.mk K _ _ 1, fun h ↦ matrix_one_tmul_one_ne_zero K (LinearMap.congr_fun h 1),
    isUnitalInfinitesimalBialgebra_matrix_mk_one K⟩

/-- Over any nontrivial commutative ring $K$, the noncommutative matrix algebra $M_2(K)$ carries a
nonzero connected Joni–Rota infinitesimal bialgebra coproduct with $F_3(M_2(K)) = \top$. -/
theorem exists_nontrivial_connected_joniRotaInfinitesimalBialgebra :
    ∃ (_ : Nontrivial (Matrix (Fin 2) (Fin 2) K))
      (Δ : Matrix (Fin 2) (Fin 2) K →ₗ[K]
        Matrix (Fin 2) (Fin 2) K ⊗[K] Matrix (Fin 2) (Fin 2) K)
      (_ : Δ ≠ 0) (_ : IsJoniRotaInfinitesimalBialgebra Δ) (_ : IsConnectedCoalgebra Δ),
      primFiltration Δ 3 = ⊤ :=
  ⟨inferInstance, principalJoniRotaComul K (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K)),
    principalJoniRotaComul_matrixSingle_ne_zero K,
    isJoniRotaInfinitesimalBialgebra_matrixSingle K,
    isConnectedCoalgebra_matrixSingle K,
    primFiltration_principalJoniRotaComul_three_eq_top (by simp)⟩

end Nontrivial

end Witnesses

end InfinitesimalBialgebra

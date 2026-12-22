module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Arakelov Divisors: Lattice-Ordered Abelian Group and Effectivity

Let $K$ be a number field with ring of integers $\mathcal{O}_K$, maximal spectrum of height-one
primes $\mathrm{HeightOneSpectrum}(\mathcal{O}_K)$, and set of archimedean places
$\mathrm{InfinitePlace}(K)$. An *Arakelov divisor* on $\overline{\mathrm{Spec}(\mathcal{O}_K)}$
is a pair $D = (D_{\mathrm{fin}}, D_\infty)$ consisting of a finitely supported integer
combination of nonzero prime ideals of $\mathcal{O}_K$ together with real archimedean weights at
the infinite places of $K$.

This module defines `NumberField.ArakelovDivisor K`, equips it with its componentwise
lattice-ordered abelian group structure, constructs the product equivalence and split finite and
archimedean embeddings, defines the effectivity predicate $0 \le D$, and records separating
effectivity witnesses over $\mathbb{Q}$.

## Main declarations

- `NumberField.ArakelovDivisor`: Arakelov divisors $(D_{\mathrm{fin}}, D_\infty)$ over $K$, with
  `AddCommGroup`, `Lattice`, `IsOrderedAddMonoid`, and `Nontrivial` instances.
- `NumberField.ArakelovDivisor.equivProd`, `NumberField.ArakelovDivisor.ofFinite`,
  `NumberField.ArakelovDivisor.ofInfinite`,
  `NumberField.ArakelovDivisor.ofFinite_finPart_add_ofInfinite_infPart`: additive product
  equivalence, split finite and archimedean embeddings, and canonical decomposition.
- `NumberField.ArakelovDivisor.IsEffective`,
  `NumberField.ArakelovDivisor.isEffective_ofInfinite_one_rat`,
  `NumberField.ArakelovDivisor.not_isEffective_ofInfinite_neg_one_rat`: effectivity predicate
  $0 \le D$ and separating witnesses over $\mathbb{Q}$.

## References

* Alain Connes, Caterina Consani, *Riemann-Roch for the ring $\mathbb Z$*, arXiv:2306.00456
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open IsDedekindDomain NumberField

namespace NumberField

/-- An Arakelov divisor on $\overline{\mathrm{Spec}(\mathcal{O}_K)}$ over a number field $K$,
consisting of a finitely supported formal integer combination `finPart` of height-one prime ideals
of $\mathcal{O}_K$ and a real-valued archimedean weight function `infPart` on `InfinitePlace K`. -/
@[ext]
structure ArakelovDivisor (K : Type*) [Field K] [NumberField K] where
  /-- The finite Weil divisor component on $\mathrm{HeightOneSpectrum}(\mathcal{O}_K)$. -/
  finPart : HeightOneSpectrum (𝓞 K) →₀ ℤ
  /-- The archimedean weight function on $\mathrm{InfinitePlace}(K)$. -/
  infPart : InfinitePlace K → ℝ

namespace ArakelovDivisor

section GroupAndOrder

variable {K : Type*} [Field K] [NumberField K]

/-- The zero Arakelov divisor $(0, 0)$. -/
noncomputable instance instZero : Zero (ArakelovDivisor K) := ⟨⟨0, 0⟩⟩

/-- Componentwise addition of Arakelov divisors. -/
noncomputable instance instAdd : Add (ArakelovDivisor K) :=
  ⟨fun D E ↦ ⟨D.finPart + E.finPart, D.infPart + E.infPart⟩⟩

/-- Componentwise negation of Arakelov divisors. -/
noncomputable instance instNeg : Neg (ArakelovDivisor K) :=
  ⟨fun D ↦ ⟨-D.finPart, -D.infPart⟩⟩

/-- Componentwise subtraction of Arakelov divisors. -/
noncomputable instance instSub : Sub (ArakelovDivisor K) :=
  ⟨fun D E ↦ ⟨D.finPart - E.finPart, D.infPart - E.infPart⟩⟩

/-- Componentwise natural-number scalar multiplication on Arakelov divisors. -/
noncomputable instance instSMulNat : SMul ℕ (ArakelovDivisor K) :=
  ⟨fun n D ↦ ⟨n • D.finPart, n • D.infPart⟩⟩

/-- Componentwise integer scalar multiplication on Arakelov divisors. -/
noncomputable instance instSMulInt : SMul ℤ (ArakelovDivisor K) :=
  ⟨fun n D ↦ ⟨n • D.finPart, n • D.infPart⟩⟩

/-- The finite component of the zero Arakelov divisor is `0`. -/
@[simp, grind =] lemma zero_finPart : (0 : ArakelovDivisor K).finPart = 0 := rfl

/-- The archimedean component of the zero Arakelov divisor is `0`. -/
@[simp, grind =] lemma zero_infPart : (0 : ArakelovDivisor K).infPart = 0 := rfl

/-- The finite component of `D + E` is `D.finPart + E.finPart`. -/
@[simp, grind =] lemma add_finPart (D E : ArakelovDivisor K) :
    (D + E).finPart = D.finPart + E.finPart := rfl

/-- The archimedean component of `D + E` is `D.infPart + E.infPart`. -/
@[simp, grind =] lemma add_infPart (D E : ArakelovDivisor K) :
    (D + E).infPart = D.infPart + E.infPart := rfl

/-- The finite component of `-D` is `-D.finPart`. -/
@[simp, grind =] lemma neg_finPart (D : ArakelovDivisor K) : (-D).finPart = -D.finPart := rfl

/-- The archimedean component of `-D` is `-D.infPart`. -/
@[simp, grind =] lemma neg_infPart (D : ArakelovDivisor K) : (-D).infPart = -D.infPart := rfl

/-- The finite component of `D - E` is `D.finPart - E.finPart`. -/
@[simp, grind =] lemma sub_finPart (D E : ArakelovDivisor K) :
    (D - E).finPart = D.finPart - E.finPart := rfl

/-- The archimedean component of `D - E` is `D.infPart - E.infPart`. -/
@[simp, grind =] lemma sub_infPart (D E : ArakelovDivisor K) :
    (D - E).infPart = D.infPart - E.infPart := rfl

/-- The finite component of `n • D` (`n : ℕ`) is `n • D.finPart`. -/
@[simp, grind =] lemma nsmul_finPart (n : ℕ) (D : ArakelovDivisor K) :
    (n • D).finPart = n • D.finPart := rfl

/-- The archimedean component of `n • D` (`n : ℕ`) is `n • D.infPart`. -/
@[simp, grind =] lemma nsmul_infPart (n : ℕ) (D : ArakelovDivisor K) :
    (n • D).infPart = n • D.infPart := rfl

/-- The finite component of `n • D` (`n : ℤ`) is `n • D.finPart`. -/
@[simp, grind =] lemma zsmul_finPart (n : ℤ) (D : ArakelovDivisor K) :
    (n • D).finPart = n • D.finPart := rfl

/-- The archimedean component of `n • D` (`n : ℤ`) is `n • D.infPart`. -/
@[simp, grind =] lemma zsmul_infPart (n : ℤ) (D : ArakelovDivisor K) :
    (n • D).infPart = n • D.infPart := rfl

/-- Arakelov divisors over $K$ form an abelian group under componentwise addition. -/
noncomputable instance instAddCommGroup : AddCommGroup (ArakelovDivisor K) where
  add_assoc D E F := by ext <;> simp [add_assoc]
  zero_add D := by ext <;> simp
  add_zero D := by ext <;> simp
  nsmul n D := n • D
  nsmul_zero D := by ext <;> simp
  nsmul_succ n D := by ext p; (· simp [succ_nsmul]); (· simp [add_mul])
  zsmul n D := n • D
  zsmul_zero' D := by ext <;> simp
  zsmul_succ' n D := by ext p; (· simp [Nat.cast_add, add_smul]); (· simp [Nat.cast_add, add_mul])
  zsmul_neg' n D := by
    ext p
    · simp [Int.negSucc_eq, neg_smul, Nat.cast_add, add_smul]
    · simp [Int.negSucc_eq, add_mul]
  neg_add_cancel D := by ext <;> simp
  sub_eq_add_neg D E := by ext <;> simp [sub_eq_add_neg]
  add_comm D E := by ext <;> simp [add_comm]

/-- The canonical additive isomorphism between `ArakelovDivisor K` and the product of finite Weil
divisors on $\mathcal{O}_K$ with real functions on `InfinitePlace K`. -/
noncomputable def equivProd :
    ArakelovDivisor K ≃+ (HeightOneSpectrum (𝓞 K) →₀ ℤ) × (InfinitePlace K → ℝ) where
  toFun D := (D.finPart, D.infPart)
  invFun P := ⟨P.1, P.2⟩
  left_inv D := by cases D; rfl
  right_inv P := by cases P; rfl
  map_add' _ _ := rfl

/-- Evaluation formula for the additive product equivalence `equivProd`. -/
@[simp, grind =] lemma equivProd_apply (D : ArakelovDivisor K) :
    equivProd D = (D.finPart, D.infPart) := rfl

/-- Evaluation formula for the inverse additive product equivalence `equivProd.symm`. -/
@[simp, grind =] lemma equivProd_symm_apply
    (P : (HeightOneSpectrum (𝓞 K) →₀ ℤ) × (InfinitePlace K → ℝ)) :
    equivProd.symm P = ⟨P.1, P.2⟩ := rfl

/-- The split additive embedding $\iota_{\mathrm{fin}}$ sending a finite Weil divisor
$D_{\mathrm{fin}}$ to $(D_{\mathrm{fin}}, 0)$. -/
noncomputable def ofFinite : (HeightOneSpectrum (𝓞 K) →₀ ℤ) →+ ArakelovDivisor K where
  toFun D_fin := ⟨D_fin, 0⟩
  map_zero' := rfl
  map_add' D₁ D₂ := by ext <;> simp

/-- The finite component of `ofFinite D_fin` is `D_fin`. -/
@[simp, grind =] lemma ofFinite_finPart (D_fin : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    (ofFinite D_fin).finPart = D_fin := rfl

/-- The archimedean component of `ofFinite D_fin` is `0`. -/
@[simp, grind =] lemma ofFinite_infPart (D_fin : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    (ofFinite D_fin).infPart = 0 := rfl

/-- The finite-part embedding `ofFinite` is injective. -/
theorem ofFinite_injective : Function.Injective (ofFinite (K := K)) :=
  fun _ _ h ↦ congrArg ArakelovDivisor.finPart h

/-- The split additive embedding $\iota_\infty$ sending an archimedean weight function $D_\infty$
to $(0, D_\infty)$. -/
noncomputable def ofInfinite : (InfinitePlace K → ℝ) →+ ArakelovDivisor K where
  toFun D_inf := ⟨0, D_inf⟩
  map_zero' := rfl
  map_add' D₁ D₂ := by ext <;> simp

/-- The finite component of `ofInfinite D_inf` is `0`. -/
@[simp, grind =] lemma ofInfinite_finPart (D_inf : InfinitePlace K → ℝ) :
    (ofInfinite D_inf).finPart = 0 := rfl

/-- The archimedean component of `ofInfinite D_inf` is `D_inf`. -/
@[simp, grind =] lemma ofInfinite_infPart (D_inf : InfinitePlace K → ℝ) :
    (ofInfinite D_inf).infPart = D_inf := rfl

/-- The archimedean embedding `ofInfinite` is injective. -/
theorem ofInfinite_injective : Function.Injective (ofInfinite (K := K)) :=
  fun _ _ h ↦ congrArg ArakelovDivisor.infPart h

/-- Every Arakelov divisor decomposes canonically into its finite and archimedean embeddings. -/
@[simp] theorem ofFinite_finPart_add_ofInfinite_infPart (D : ArakelovDivisor K) :
    ofFinite D.finPart + ofInfinite D.infPart = D := by ext <;> simp

/-- Componentwise partial order on Arakelov divisors: $D \le E$ iff $D_{\mathrm{fin}}(\mathfrak{p})
\le E_{\mathrm{fin}}(\mathfrak{p})$ for all $\mathfrak{p}$ and $D_\infty(w) \le E_\infty(w)$ for
all $w$. -/
instance instLE : LE (ArakelovDivisor K) :=
  ⟨fun D E ↦ (∀ p, D.finPart p ≤ E.finPart p) ∧ ∀ w, D.infPart w ≤ E.infPart w⟩

/-- Strict componentwise order on Arakelov divisors. -/
instance instLT : LT (ArakelovDivisor K) := ⟨fun D E ↦ D ≤ E ∧ ¬ E ≤ D⟩

/-- Componentwise supremum of Arakelov divisors. -/
noncomputable instance instSup : Max (ArakelovDivisor K) :=
  ⟨fun D E ↦ ⟨D.finPart ⊔ E.finPart, D.infPart ⊔ E.infPart⟩⟩

/-- Componentwise infimum of Arakelov divisors. -/
noncomputable instance instInf : Min (ArakelovDivisor K) :=
  ⟨fun D E ↦ ⟨D.finPart ⊓ E.finPart, D.infPart ⊓ E.infPart⟩⟩

/-- Characterization of the componentwise order `D ≤ E` on `ArakelovDivisor K`. -/
lemma le_def {D E : ArakelovDivisor K} :
    D ≤ E ↔ (∀ p, D.finPart p ≤ E.finPart p) ∧ ∀ w, D.infPart w ≤ E.infPart w := Iff.rfl

/-- The finite component of `D ⊔ E` is `D.finPart ⊔ E.finPart`. -/
@[simp, grind =] lemma sup_finPart (D E : ArakelovDivisor K) :
    (D ⊔ E).finPart = D.finPart ⊔ E.finPart := rfl

/-- The archimedean component of `D ⊔ E` is `D.infPart ⊔ E.infPart`. -/
@[simp, grind =] lemma sup_infPart (D E : ArakelovDivisor K) :
    (D ⊔ E).infPart = D.infPart ⊔ E.infPart := rfl

/-- The finite component of `D ⊓ E` is `D.finPart ⊓ E.finPart`. -/
@[simp, grind =] lemma inf_finPart (D E : ArakelovDivisor K) :
    (D ⊓ E).finPart = D.finPart ⊓ E.finPart := rfl

/-- The archimedean component of `D ⊓ E` is `D.infPart ⊓ E.infPart`. -/
@[simp, grind =] lemma inf_infPart (D E : ArakelovDivisor K) :
    (D ⊓ E).infPart = D.infPart ⊓ E.infPart := rfl

/-- Arakelov divisors form a lattice under componentwise order, supremum, and infimum. -/
noncomputable instance instLattice : Lattice (ArakelovDivisor K) where
  le := (· ≤ ·)
  lt := (· < ·)
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl := fun _ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  le_trans := fun _ _ _ h₁ h₂ ↦
    ⟨fun p ↦ (h₁.1 p).trans (h₂.1 p), fun w ↦ (h₁.2 w).trans (h₂.2 w)⟩
  lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
  le_antisymm := fun _ _ h₁ h₂ ↦
    ArakelovDivisor.ext (Finsupp.ext fun p ↦ (h₁.1 p).antisymm (h₂.1 p))
      (funext fun w ↦ (h₁.2 w).antisymm (h₂.2 w))
  le_sup_left := fun D _ ↦
    ⟨fun p ↦ le_sup_left (a := D.finPart p), fun w ↦ le_sup_left (a := D.infPart w)⟩
  le_sup_right := fun _ E ↦
    ⟨fun p ↦ le_sup_right (b := E.finPart p), fun w ↦ le_sup_right (b := E.infPart w)⟩
  sup_le := fun _ _ _ h₁ h₂ ↦
    ⟨fun p ↦ sup_le (h₁.1 p) (h₂.1 p), fun w ↦ sup_le (h₁.2 w) (h₂.2 w)⟩
  inf_le_left := fun D _ ↦
    ⟨fun p ↦ inf_le_left (a := D.finPart p), fun w ↦ inf_le_left (a := D.infPart w)⟩
  inf_le_right := fun _ E ↦
    ⟨fun p ↦ inf_le_right (b := E.finPart p), fun w ↦ inf_le_right (b := E.infPart w)⟩
  le_inf := fun _ _ _ h₁ h₂ ↦
    ⟨fun p ↦ le_inf (h₁.1 p) (h₂.1 p), fun w ↦ le_inf (h₁.2 w) (h₂.2 w)⟩

/-- Componentwise addition on `ArakelovDivisor K` is translation-invariant with respect to the
componentwise lattice order, making `ArakelovDivisor K` a lattice-ordered abelian group. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (ArakelovDivisor K) where
  add_le_add_left := fun _ _ h C ↦
    le_def.mpr ⟨fun p ↦ add_le_add_left (h.1 p) (C.finPart p),
      fun w ↦ add_le_add_left (h.2 w) (C.infPart w)⟩

/-- `ArakelovDivisor K` is nontrivial for every number field `K`. -/
instance instNontrivial : Nontrivial (ArakelovDivisor K) := by
  refine ⟨⟨0, ofInfinite fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have hw := congrFun (congrArg ArakelovDivisor.infPart h) (Classical.choice inferInstance)
  norm_num at hw

/-- An Arakelov divisor $D$ is *effective* if $0 \le D$. -/
def IsEffective (D : ArakelovDivisor K) : Prop := 0 ≤ D

/-- Definitional equality `D.IsEffective = (0 ≤ D)`. -/
lemma isEffective_def (D : ArakelovDivisor K) : D.IsEffective = (0 ≤ D) := rfl

/-- Componentwise characterization of effectivity of an Arakelov divisor. -/
@[simp, grind =] lemma isEffective_iff (D : ArakelovDivisor K) :
    D.IsEffective ↔ (∀ p, 0 ≤ D.finPart p) ∧ ∀ w, 0 ≤ D.infPart w := by simp [IsEffective, le_def]

/-- An Arakelov divisor `D` is effective if and only if `0 ≤ D`. -/
lemma isEffective_iff_nonneg (D : ArakelovDivisor K) : D.IsEffective ↔ 0 ≤ D := Iff.rfl

end GroupAndOrder

section EffectivityWitnesses

/-- Over $\mathbb{Q}$, the archimedean divisor with constant weight $1$ is effective. -/
theorem isEffective_ofInfinite_one_rat :
    (ofInfinite (fun _ : InfinitePlace ℚ ↦ (1 : ℝ))).IsEffective := by simp

/-- Over $\mathbb{Q}$, the archimedean divisor with constant weight $-1$ is not effective. -/
theorem not_isEffective_ofInfinite_neg_one_rat :
    ¬ (ofInfinite (fun _ : InfinitePlace ℚ ↦ (-1 : ℝ))).IsEffective := by
  rw [isEffective_iff]
  push Not
  exact fun _ ↦ ⟨Rat.infinitePlace, by norm_num⟩

end EffectivityWitnesses

end ArakelovDivisor

end NumberField

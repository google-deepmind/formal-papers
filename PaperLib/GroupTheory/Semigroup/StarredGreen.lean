module

public import PaperLib.GroupTheory.Semigroup.LeftAmple

/-!
# Starred Green's Equivalences on Semigroups

This module develops the dual and lattice theory of Pastijn–Fountain starred Green's equivalences
on an arbitrary semigroup `S`, complementing `Semigroup.GreenRStar` from
`PaperLib.GroupTheory.Semigroup.LeftAmple`:

1. **Green's $\mathcal{L}^*$ relation**: `PaperLib.Semigroup.GreenLStar`, right-congruence
   compatibility (`PaperLib.Semigroup.GreenLStar.mul_right`), idempotent characterization
   (`PaperLib.Semigroup.greenLStar_idempotent_iff`), uniqueness of commuting idempotents in each
   $\mathcal{L}^*$-class (`PaperLib.Semigroup.eq_of_greenLStar_of_isIdempotentElem`), inclusion of
   and regular-semigroup coincidence with $\mathcal{L}$ (`PaperLib.Semigroup.GreenL.greenLStar`,
   `PaperLib.Semigroup.IsRegular.greenLStar_iff_greenL`), monoid specialization
   (`PaperLib.Semigroup.greenLStar_monoid_iff`), `MulOpposite` duality with $\mathcal{R}^*$
   (`PaperLib.Semigroup.greenLStar_op_iff_greenRStar`,
   `PaperLib.Semigroup.greenRStar_op_iff_greenLStar`), reflection along injective multiplicative
   homomorphisms (`PaperLib.Semigroup.greenLStar_of_injective_map`), and `MulEquiv` invariance
   (`PaperLib.MulEquiv.greenLStar_iff`).
2. **Oversemigroup characterization of $\mathcal{L}^*$**: `PaperLib.Semigroup.GreenLStarOver` and
   the equivalence `PaperLib.Semigroup.greenLStar_iff_greenLStarOver` via the left regular
   representation on `WithOne S`.
3. **Starred meet and join equivalences $\mathcal{H}^*$ and $\mathcal{D}^*$**:
   `PaperLib.Semigroup.GreenHStar` ($\mathcal{L}^* \cap \mathcal{R}^*$) with unconditional
   uniqueness of idempotents per $\mathcal{H}^*$-class
   (`PaperLib.Semigroup.eq_of_greenHStar_of_isIdempotentElem`), and
   `PaperLib.Semigroup.GreenDStar` ($\mathcal{L}^* \vee \mathcal{R}^*$) with least-equivalence
   characterization (`PaperLib.Semigroup.greenDStar_iff_forall_equivalence`), three-step chain
   constructors (`PaperLib.Semigroup.greenDStar_of_greenRStar_greenLStar_greenRStar`,
   `PaperLib.Semigroup.greenDStar_of_greenLStar_greenRStar_greenLStar`), coincidence with
   $\mathcal{H}$ and $\mathcal{D}$ on regular semigroups
   (`PaperLib.Semigroup.IsRegular.greenHStar_iff_greenH`,
   `PaperLib.Semigroup.IsRegular.greenDStar_iff_greenD`), `MulOpposite` and `MulEquiv` invariance,
   and nontrivial separation witnesses on `Multiplicative ℕ`
   (`PaperLib.Semigroup.exists_greenLStar_and_not_greenL`,
   `PaperLib.Semigroup.exists_greenHStar_and_not_greenH`,
   `PaperLib.Semigroup.exists_greenDStar_and_not_greenD`).

## Main declarations

- `PaperLib.Semigroup.GreenLStar`, `PaperLib.Semigroup.greenLStar_equivalence`,
  `PaperLib.Semigroup.GreenLStar.mul_right`, `PaperLib.Semigroup.greenLStar_idempotent_iff`,
  `PaperLib.Semigroup.eq_of_greenLStar_of_isIdempotentElem`,
  `PaperLib.Semigroup.GreenL.greenLStar`, `PaperLib.Semigroup.IsRegular.greenLStar_iff_greenL`,
  `PaperLib.Semigroup.greenLStar_monoid_iff`, `PaperLib.Semigroup.greenLStar_op_iff_greenRStar`,
  `PaperLib.Semigroup.greenRStar_op_iff_greenLStar`,
  `PaperLib.Semigroup.greenLStar_of_injective_map`,
  `PaperLib.Semigroup.greenRStar_of_injective_map`, `PaperLib.MulEquiv.greenLStar_iff`.
- `PaperLib.Semigroup.GreenLStarOver`, `PaperLib.Semigroup.greenLStar_iff_greenLStarOver`.
- `PaperLib.Semigroup.GreenHStar`, `PaperLib.Semigroup.greenHStar_equivalence`,
  `PaperLib.Semigroup.eq_of_greenHStar_of_isIdempotentElem`,
  `PaperLib.Semigroup.GreenH.greenHStar`, `PaperLib.Semigroup.IsRegular.greenHStar_iff_greenH`,
  `PaperLib.Semigroup.greenHStar_of_injective_map`, `PaperLib.Semigroup.greenHStar_op_iff`,
  `PaperLib.MulEquiv.greenHStar_iff`.
- `PaperLib.Semigroup.GreenDStar`, `PaperLib.Semigroup.greenDStar_equivalence`,
  `PaperLib.Semigroup.GreenD.greenDStar`, `PaperLib.Semigroup.IsRegular.greenDStar_iff_greenD`,
  `PaperLib.Semigroup.greenDStar_iff_forall_equivalence`,
  `PaperLib.Semigroup.greenDStar_of_greenRStar_greenLStar_greenRStar`,
  `PaperLib.Semigroup.greenDStar_of_greenLStar_greenRStar_greenLStar`,
  `PaperLib.Semigroup.greenDStar_op_iff`, `PaperLib.MulEquiv.greenDStar_iff`.
- `PaperLib.Semigroup.exists_greenLStar_and_not_greenL`,
  `PaperLib.Semigroup.exists_greenHStar_and_not_greenH`,
  `PaperLib.Semigroup.exists_greenDStar_and_not_greenD`.

## References

* B. Ali, M. A. Jada, M. M. Zubairu, *On the Ranks of Semigroup of Order-preserving or
  Order-reversing Partial Contraction Mappings on a Finite Chain*, arXiv:2206.15299 (2022)
  (source licensed under CC BY 4.0).
-/

public section

universe u

open Semigroup

namespace PaperLib.Semigroup

section WithOneHelpers

private def mapWithOneHom {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) :
    WithOne S →* WithOne T where
  toFun := WithOne.recOneCoe 1 fun s ↦ (f s : WithOne T)
  map_one' := rfl
  map_mul' u v := WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
    WithOne.cases_on v (by rw [mul_one]; exact (mul_one _).symm) fun y ↦ by
      rw [← WithOne.coe_mul]; exact (congrArg _ (map_mul f x y)).trans (WithOne.coe_mul _ _)

private lemma mapWithOneHom_coe {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (s : S) :
    mapWithOneHom f ↑s = ↑(f s) := rfl

private lemma mapWithOneHom_injective {S T : Type*} [Mul S] [Mul T] {f : S →ₙ* T}
    (hf : Function.Injective f) : Function.Injective (mapWithOneHom f) := fun u v huv ↦ by
  cases u <;> cases v
  · rfl
  · exact False.elim (WithOne.one_ne_coe huv)
  · exact False.elim (WithOne.coe_ne_one huv)
  · exact congrArg WithOne.coe (hf (WithOne.coe_inj.mp huv))

private def foldWithOneMulHom {M : Type*} [Monoid M] : WithOne M →* M where
  toFun := WithOne.recOneCoe 1 id
  map_one' := rfl
  map_mul' u v := WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
    WithOne.cases_on v (by rw [mul_one]; exact (mul_one x).symm) fun _ ↦ by
      rw [← WithOne.coe_mul]; rfl

private lemma coe_mul_eq_coe_mul_foldWithOneMulHom {M : Type*} [Monoid M] (a : M)
    (u : WithOne M) : (a : WithOne M) * u = ((a * foldWithOneMulHom u : M) : WithOne M) := by
  cases u with
  | one => rw [mul_one, map_one, mul_one]
  | coe _ => rw [← WithOne.coe_mul]; rfl

private def opWithOneMap {S : Type*} : WithOne S → WithOne Sᵐᵒᵖ :=
  WithOne.recOneCoe 1 fun s ↦ (MulOpposite.op s : WithOne Sᵐᵒᵖ)

private lemma opWithOneMap_coe {S : Type*} (s : S) :
    opWithOneMap (s : WithOne S) = (MulOpposite.op s : WithOne Sᵐᵒᵖ) := rfl

private lemma opWithOneMap_mul {S : Type*} [Mul S] (u v : WithOne S) :
    opWithOneMap (u * v) = opWithOneMap v * opWithOneMap u :=
  WithOne.cases_on u (by rw [one_mul]; exact (mul_one _).symm) fun _ ↦
    WithOne.cases_on v (by rw [mul_one]; exact (one_mul _).symm) fun _ ↦ by
      rw [← WithOne.coe_mul, opWithOneMap_coe, opWithOneMap_coe, opWithOneMap_coe,
        MulOpposite.op_mul, WithOne.coe_mul]

private def unopWithOneMap {S : Type*} : WithOne Sᵐᵒᵖ → WithOne S :=
  WithOne.recOneCoe 1 fun s ↦ (s.unop : WithOne S)

private lemma unopWithOneMap_coe {S : Type*} (s : Sᵐᵒᵖ) :
    unopWithOneMap (s : WithOne Sᵐᵒᵖ) = (s.unop : WithOne S) := rfl

private lemma unopWithOneMap_mul {S : Type*} [Mul S] (u v : WithOne Sᵐᵒᵖ) :
    unopWithOneMap (u * v) = unopWithOneMap v * unopWithOneMap u :=
  WithOne.cases_on u (by rw [one_mul]; exact (mul_one _).symm) fun _ ↦
    WithOne.cases_on v (by rw [mul_one]; exact (one_mul _).symm) fun _ ↦ by
      rw [← WithOne.coe_mul, unopWithOneMap_coe, unopWithOneMap_coe, unopWithOneMap_coe,
        MulOpposite.unop_mul, WithOne.coe_mul]

private lemma opWithOneMap_injective {S : Type*} : Function.Injective (opWithOneMap (S := S)) :=
  fun u v huv ↦ by
    cases u <;> cases v
    · rfl
    · exact False.elim (WithOne.one_ne_coe huv)
    · exact False.elim (WithOne.coe_ne_one huv)
    · exact congrArg WithOne.coe (MulOpposite.op_injective (WithOne.coe_inj.mp huv))

private lemma unopWithOneMap_injective {S : Type*} :
    Function.Injective (unopWithOneMap (S := S)) := fun u v huv ↦ by
  cases u <;> cases v
  · rfl
  · exact False.elim (WithOne.one_ne_coe huv)
  · exact False.elim (WithOne.coe_ne_one huv)
  · exact congrArg WithOne.coe (MulOpposite.unop_injective (WithOne.coe_inj.mp huv))

end WithOneHelpers

/-! ### 1. Green's $\mathcal{L}^*$ Relation -/

section GreenLStar
variable {S : Type*} [Semigroup S]

/-- Green's starred left relation $a \mathrel{\mathcal{L}^*} b$ on a semigroup $S$:
for all $x, y \in S^1$, $a x = a y \iff b x = b y$. -/
@[expose] def GreenLStar (a b : S) : Prop :=
  ∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y ↔
    (b : WithOne S) * x = (b : WithOne S) * y

lemma greenLStar_def (a b : S) :
    GreenLStar a b = (∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y ↔
      (b : WithOne S) * x = (b : WithOne S) * y) := rfl

@[grind =]
theorem greenLStar_iff {a b : S} :
    GreenLStar a b ↔ ∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y ↔
      (b : WithOne S) * x = (b : WithOne S) * y := Iff.rfl

/-- Reflexivity of `PaperLib.Semigroup.GreenLStar`. -/
@[refl] theorem GreenLStar.refl (a : S) : GreenLStar a a := fun _ _ ↦ Iff.rfl

/-- Symmetry of `PaperLib.Semigroup.GreenLStar`. -/
@[symm] theorem GreenLStar.symm {a b : S} (h : GreenLStar a b) : GreenLStar b a :=
  fun x y ↦ (h x y).symm

/-- Transitivity of `PaperLib.Semigroup.GreenLStar`. -/
theorem GreenLStar.trans {a b c : S} (hab : GreenLStar a b) (hbc : GreenLStar b c) :
    GreenLStar a c := fun x y ↦ (hab x y).trans (hbc x y)

/-- `PaperLib.Semigroup.GreenLStar` is an equivalence relation on $S$. -/
theorem greenLStar_equivalence : Equivalence (GreenLStar (S := S)) := ⟨.refl, .symm, .trans⟩

/-- `PaperLib.Semigroup.GreenLStar` is a right congruence on $S$. -/
theorem GreenLStar.mul_right {a b : S} (h : GreenLStar a b) (c : S) :
    GreenLStar (a * c) (b * c) := fun x y ↦ by
  simp only [WithOne.coe_mul, mul_assoc]
  exact h ((c : WithOne S) * x) ((c : WithOne S) * y)

/-- For $e \in E(S)$, $a \mathrel{\mathcal{L}^*} e$ iff $a e = a$ and
$a x = a y \implies e x = e y$ for all $x, y \in S^1$. -/
theorem greenLStar_idempotent_iff {a e : S} (he : IsIdempotentElem e) :
    GreenLStar a e ↔ a * e = a ∧ ∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y →
      (e : WithOne S) * x = (e : WithOne S) * y := by
  refine ⟨fun h ↦ ⟨?_, fun x y hxy ↦ (h x y).mp hxy⟩, fun ⟨hae, hcancel⟩ x y ↦ ⟨hcancel x y, ?_⟩⟩
  · have h1 := (h (e : WithOne S) 1).mpr (by rw [← WithOne.coe_mul, he.eq, mul_one])
    rw [← WithOne.coe_mul, mul_one] at h1
    exact WithOne.coe_inj.mp h1
  · intro hxy
    calc (a : WithOne S) * x = (a : WithOne S) * ((e : WithOne S) * x) := by
          rw [← mul_assoc, ← WithOne.coe_mul, hae]
      _ = (a : WithOne S) * y := by rw [hxy, ← mul_assoc, ← WithOne.coe_mul, hae]

/-- In a semigroup with commuting idempotents, each $\mathcal{L}^*$-class has at most one
idempotent. -/
theorem eq_of_greenLStar_of_isIdempotentElem
    (hComm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : GreenLStar e f) :
    e = f :=
  ((greenLStar_idempotent_iff hf).mp h).1.symm.trans <|
    (hComm he hf).trans ((greenLStar_idempotent_iff he).mp h.symm).1

/-- Green's $\mathcal{L}$ relation is contained in $\mathcal{L}^*$. -/
theorem GreenL.greenLStar {a b : S} (h : GreenL a b) : GreenLStar a b := by
  obtain ⟨h1, h2⟩ := greenL_iff.mp h
  obtain ⟨u, hu⟩ := greenLLE_iff.mp h1
  obtain ⟨v, hv⟩ := greenLLE_iff.mp h2
  exact fun x y ↦ ⟨fun hxy ↦ by rw [← hv, mul_assoc, hxy, ← mul_assoc],
    fun hxy ↦ by rw [← hu, mul_assoc, hxy, ← mul_assoc]⟩

/-- In any regular semigroup $S$, Green's relations $\mathcal{L}^*$ and $\mathcal{L}$ coincide. -/
theorem IsRegular.greenLStar_iff_greenL (hS : IsRegular S) {a b : S} :
    GreenLStar a b ↔ GreenL a b := by
  refine ⟨fun h ↦ ?_, GreenL.greenLStar⟩
  have hle : ∀ {u v : S}, GreenLStar u v → GreenLLE v u := fun {u v} huv ↦ by
    obtain ⟨u', hu'⟩ := isRegular_iff.mp hS u
    have h2 := (huv ((u' * u : S) : WithOne S) 1).mp
      (by rw [← WithOne.coe_mul, ← mul_assoc, hu', mul_one])
    rw [← WithOne.coe_mul, mul_one] at h2
    exact greenLLE_iff.mpr
      ⟨(v * u' : S), by rw [← WithOne.coe_mul, mul_assoc, WithOne.coe_inj.mp h2]⟩
  exact greenL_iff.mpr ⟨hle h.symm, hle h⟩

/-- Passing to `MulOpposite` swaps `PaperLib.Semigroup.GreenLStar` and `Semigroup.GreenRStar`. -/
@[grind =]
theorem greenLStar_op_iff_greenRStar {a b : S} :
    GreenLStar (MulOpposite.op a) (MulOpposite.op b) ↔ GreenRStar a b := by
  rw [greenLStar_iff, greenRStar_iff]
  refine ⟨fun h x y ↦ ?_, fun h u v ↦ ?_⟩
  · have hxy := h (opWithOneMap x) (opWithOneMap y)
    rwa [← opWithOneMap_coe, ← opWithOneMap_mul, ← opWithOneMap_mul,
      opWithOneMap_injective.eq_iff, ← opWithOneMap_coe, ← opWithOneMap_mul,
      ← opWithOneMap_mul, opWithOneMap_injective.eq_iff] at hxy
  · have huv := h (unopWithOneMap u) (unopWithOneMap v)
    rwa [← MulOpposite.unop_op a, ← unopWithOneMap_coe, ← unopWithOneMap_mul,
      ← unopWithOneMap_mul, unopWithOneMap_injective.eq_iff, ← MulOpposite.unop_op b,
      ← unopWithOneMap_coe, ← unopWithOneMap_mul, ← unopWithOneMap_mul,
      unopWithOneMap_injective.eq_iff] at huv

/-- Passing to `MulOpposite` swaps `Semigroup.GreenRStar` and `PaperLib.Semigroup.GreenLStar`. -/
@[grind =]
theorem greenRStar_op_iff_greenLStar {a b : S} :
    GreenRStar (MulOpposite.op a) (MulOpposite.op b) ↔ GreenLStar a b := by
  rw [greenRStar_iff, greenLStar_iff]
  refine ⟨fun h x y ↦ ?_, fun h u v ↦ ?_⟩
  · have hxy := h (opWithOneMap x) (opWithOneMap y)
    rwa [← opWithOneMap_coe, ← opWithOneMap_mul, ← opWithOneMap_mul,
      opWithOneMap_injective.eq_iff, ← opWithOneMap_coe, ← opWithOneMap_mul,
      ← opWithOneMap_mul, opWithOneMap_injective.eq_iff] at hxy
  · have huv := h (unopWithOneMap u) (unopWithOneMap v)
    rwa [← MulOpposite.unop_op a, ← unopWithOneMap_coe, ← unopWithOneMap_mul,
      ← unopWithOneMap_mul, unopWithOneMap_injective.eq_iff, ← MulOpposite.unop_op b,
      ← unopWithOneMap_coe, ← unopWithOneMap_mul, ← unopWithOneMap_mul,
      unopWithOneMap_injective.eq_iff] at huv

end GreenLStar

/-- On a monoid $M$, $a \mathrel{\mathcal{L}^*} b$ iff
$\forall x, y \in M,\; a x = a y \iff b x = b y$. -/
theorem greenLStar_monoid_iff {M : Type*} [Monoid M] {a b : M} :
    GreenLStar a b ↔ ∀ x y : M, a * x = a * y ↔ b * x = b * y := by
  refine ⟨fun h x y ↦ ?_, fun h u v ↦ ?_⟩
  · simpa only [← WithOne.coe_mul, WithOne.coe_inj] using h (x : WithOne M) (y : WithOne M)
  · simp only [coe_mul_eq_coe_mul_foldWithOneMulHom, WithOne.coe_inj]
    exact h (foldWithOneMulHom u) (foldWithOneMulHom v)

/-- Injective multiplicative homomorphisms reflect `PaperLib.Semigroup.GreenLStar`. -/
theorem greenLStar_of_injective_map {S T : Type*} [Semigroup S] [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f) {a b : S} (h : GreenLStar (f a) (f b)) :
    GreenLStar a b := fun x y ↦ by
  have hinj := mapWithOneHom_injective hf
  simpa only [← hinj.eq_iff, map_mul, mapWithOneHom_coe] using
    greenLStar_iff.mp h (mapWithOneHom f x) (mapWithOneHom f y)

/-- Injective multiplicative homomorphisms reflect `Semigroup.GreenRStar`. -/
theorem greenRStar_of_injective_map {S T : Type*} [Semigroup S] [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f) {a b : S} (h : GreenRStar (f a) (f b)) :
    GreenRStar a b := fun x y ↦ by
  have hinj := mapWithOneHom_injective hf
  simpa only [← hinj.eq_iff, map_mul, mapWithOneHom_coe] using
    greenRStar_iff.mp h (mapWithOneHom f x) (mapWithOneHom f y)

end PaperLib.Semigroup

namespace PaperLib

/-- Multiplicative equivalences preserve and reflect `PaperLib.Semigroup.GreenLStar`. -/
@[grind =]
theorem MulEquiv.greenLStar_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    {a b : S} : PaperLib.Semigroup.GreenLStar (e a) (e b) ↔ PaperLib.Semigroup.GreenLStar a b :=
  ⟨PaperLib.Semigroup.greenLStar_of_injective_map (f := e.toMulHom) e.injective, fun h ↦
    PaperLib.Semigroup.greenLStar_of_injective_map (f := e.symm.toMulHom) e.symm.injective
      (by simpa only [MulEquiv.coe_toMulHom, MulEquiv.symm_apply_apply] using h)⟩

end PaperLib

namespace PaperLib.Semigroup

/-! ### 2. Oversemigroup Characterization of $\mathcal{L}^*$ -/

section GreenLStarOver
variable {S : Type u} [Semigroup S]

/-- Oversemigroup characterization of $\mathcal{L}^*$: $a$ and $b$ are $\mathcal{L}$-related in
some oversemigroup $T$ of $S$. -/
@[expose] def GreenLStarOver (a b : S) : Prop :=
  ∃ (T : Type u) (_ : Semigroup T) (f : S →ₙ* T), Function.Injective f ∧ GreenL (f a) (f b)

lemma greenLStarOver_def (a b : S) :
    GreenLStarOver a b = ∃ (T : Type u) (_ : Semigroup T) (f : S →ₙ* T),
      Function.Injective f ∧ GreenL (f a) (f b) := rfl

@[grind =]
theorem greenLStarOver_iff {a b : S} :
    GreenLStarOver a b ↔ ∃ (T : Type u) (_ : Semigroup T) (f : S →ₙ* T),
      Function.Injective f ∧ GreenL (f a) (f b) := Iff.rfl

private def leftRegRep : S →ₙ* Function.End (WithOne S) where
  toFun s x := (s : WithOne S) * x
  map_mul' s t := funext fun x ↦ by
    change ((s * t : S) : WithOne S) * x = (s : WithOne S) * ((t : WithOne S) * x)
    rw [WithOne.coe_mul, mul_assoc]

private lemma leftRegRep_injective : Function.Injective (leftRegRep (S := S)) := fun s t h ↦ by
  have h1 := congrFun h (1 : WithOne S)
  change (s : WithOne S) * 1 = (t : WithOne S) * 1 at h1
  rw [mul_one, mul_one] at h1
  exact WithOne.coe_inj.mp h1

private lemma exists_left_factor_of_greenLStar {a b : S} (h : GreenLStar a b) :
    ∃ u : Function.End (WithOne S), u * leftRegRep b = leftRegRep a := by
  classical
  let u : WithOne S → WithOne S := fun z ↦
    if hz : ∃ x : WithOne S, (b : WithOne S) * x = z then
      (a : WithOne S) * Classical.choose hz
    else z
  refine ⟨u, funext fun x ↦ ?_⟩
  change u ((b : WithOne S) * x) = (a : WithOne S) * x
  have hx : ∃ x' : WithOne S, (b : WithOne S) * x' = (b : WithOne S) * x := ⟨x, rfl⟩
  simp only [u, hx, ↓reduceDIte]
  exact (h (Classical.choose hx) x).mpr (Classical.choose_spec hx)

/-- **Oversemigroup characterization of $\mathcal{L}^*$**: $a \mathrel{\mathcal{L}^*} b$ in $S$
iff $a$ and $b$ are $\mathcal{L}$-related in some oversemigroup $T$ of $S$. -/
theorem greenLStar_iff_greenLStarOver {a b : S} : GreenLStar a b ↔ GreenLStarOver a b :=
  ⟨fun h ↦ ⟨Function.End (WithOne S), inferInstance, leftRegRep, leftRegRep_injective,
      greenL_monoid_iff.mpr
        ⟨exists_left_factor_of_greenLStar h, exists_left_factor_of_greenLStar h.symm⟩⟩,
    fun ⟨_, _, _, hf, hL⟩ ↦ greenLStar_of_injective_map hf (GreenL.greenLStar hL)⟩

end GreenLStarOver

/-! ### 3. Starred $\mathcal{H}^*$ and $\mathcal{D}^*$ Equivalences -/

section GreenHStarAndDStar
variable {S : Type*} [Semigroup S]

/-- Green's starred $\mathcal{H}$-relation $a \mathrel{\mathcal{H}^*} b$ on $S$, defined as the
intersection $\mathcal{L}^* \cap \mathcal{R}^*$. -/
@[expose] def GreenHStar (a b : S) : Prop := GreenLStar a b ∧ GreenRStar a b

lemma greenHStar_def (a b : S) : GreenHStar a b = (GreenLStar a b ∧ GreenRStar a b) := rfl

@[simp, grind =]
theorem greenHStar_iff {a b : S} : GreenHStar a b ↔ GreenLStar a b ∧ GreenRStar a b := Iff.rfl

/-- Reflexivity of `PaperLib.Semigroup.GreenHStar`. -/
@[refl] theorem GreenHStar.refl (a : S) : GreenHStar a a := ⟨GreenLStar.refl a, GreenRStar.refl a⟩

/-- Symmetry of `PaperLib.Semigroup.GreenHStar`. -/
@[symm] theorem GreenHStar.symm {a b : S} (h : GreenHStar a b) : GreenHStar b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `PaperLib.Semigroup.GreenHStar`. -/
theorem GreenHStar.trans {a b c : S} (hab : GreenHStar a b) (hbc : GreenHStar b c) :
    GreenHStar a c := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- `PaperLib.Semigroup.GreenHStar` is an equivalence relation on $S$. -/
theorem greenHStar_equivalence : Equivalence (GreenHStar (S := S)) := ⟨.refl, .symm, .trans⟩

/-- `PaperLib.Semigroup.GreenHStar` implies `PaperLib.Semigroup.GreenLStar`. -/
theorem GreenHStar.greenLStar {a b : S} (h : GreenHStar a b) : GreenLStar a b := h.1

/-- `PaperLib.Semigroup.GreenHStar` implies `Semigroup.GreenRStar`. -/
theorem GreenHStar.greenRStar {a b : S} (h : GreenHStar a b) : GreenRStar a b := h.2

/-- Every $\mathcal{H}^*$-class of any semigroup contains at most one idempotent. -/
theorem eq_of_greenHStar_of_isIdempotentElem {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (h : GreenHStar e f) : e = f :=
  ((greenLStar_idempotent_iff hf).mp h.greenLStar).1.symm.trans
    ((greenRStar_idempotent_iff he).mp h.greenRStar.symm).1

/-- Green's $\mathcal{H}$ relation is contained in $\mathcal{H}^*$. -/
theorem GreenH.greenHStar {a b : S} (h : GreenH a b) : GreenHStar a b :=
  ⟨GreenL.greenLStar h.greenL, h.greenR.greenRStar⟩

/-- In any regular semigroup $S$, Green's relations $\mathcal{H}^*$ and $\mathcal{H}$ coincide. -/
theorem IsRegular.greenHStar_iff_greenH (hS : IsRegular S) {a b : S} :
    GreenHStar a b ↔ GreenH a b := by
  rw [greenHStar_iff, greenH_iff, IsRegular.greenLStar_iff_greenL hS, hS.greenRStar_iff_greenR]

/-- Passing to `MulOpposite` preserves `PaperLib.Semigroup.GreenHStar`. -/
@[grind =]
theorem greenHStar_op_iff {a b : S} :
    GreenHStar (MulOpposite.op a) (MulOpposite.op b) ↔ GreenHStar a b :=
  (and_congr greenLStar_op_iff_greenRStar greenRStar_op_iff_greenLStar).trans and_comm

/-- Green's starred $\mathcal{D}$-relation $a \mathrel{\mathcal{D}^*} b$ on $S$, defined as the
equivalence closure $\mathcal{L}^* \vee \mathcal{R}^*$ of $\mathcal{L}^* \cup \mathcal{R}^*$. -/
@[expose] def GreenDStar (a b : S) : Prop :=
  Relation.EqvGen (fun x y : S ↦ GreenLStar x y ∨ GreenRStar x y) a b

lemma greenDStar_def (a b : S) :
    GreenDStar a b = Relation.EqvGen (fun x y : S ↦ GreenLStar x y ∨ GreenRStar x y) a b := rfl

@[simp, grind =]
theorem greenDStar_iff {a b : S} :
    GreenDStar a b ↔ Relation.EqvGen (fun x y : S ↦ GreenLStar x y ∨ GreenRStar x y) a b :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Semigroup.GreenDStar`. -/
@[refl] theorem GreenDStar.refl (a : S) : GreenDStar a a := Relation.EqvGen.refl a

/-- Symmetry of `PaperLib.Semigroup.GreenDStar`. -/
@[symm] theorem GreenDStar.symm {a b : S} (h : GreenDStar a b) : GreenDStar b a :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `PaperLib.Semigroup.GreenDStar`. -/
theorem GreenDStar.trans {a b c : S} (hab : GreenDStar a b) (hbc : GreenDStar b c) :
    GreenDStar a c := Relation.EqvGen.trans _ _ _ hab hbc

/-- `PaperLib.Semigroup.GreenDStar` is an equivalence relation on $S$. -/
theorem greenDStar_equivalence : Equivalence (GreenDStar (S := S)) := ⟨.refl, .symm, .trans⟩

/-- `PaperLib.Semigroup.GreenLStar` implies `PaperLib.Semigroup.GreenDStar`. -/
theorem GreenLStar.greenDStar {a b : S} (h : GreenLStar a b) : GreenDStar a b :=
  Relation.EqvGen.rel a b (Or.inl h)

/-- `Semigroup.GreenRStar` implies `PaperLib.Semigroup.GreenDStar`. -/
theorem GreenRStar.greenDStar {a b : S} (h : GreenRStar a b) : GreenDStar a b :=
  Relation.EqvGen.rel a b (Or.inr h)

/-- `PaperLib.Semigroup.GreenHStar` implies `PaperLib.Semigroup.GreenDStar`. -/
theorem GreenHStar.greenDStar {a b : S} (h : GreenHStar a b) : GreenDStar a b :=
  h.greenLStar.greenDStar

/-- Green's $\mathcal{D}$ relation is contained in $\mathcal{D}^*$. -/
theorem GreenD.greenDStar {a b : S} (h : GreenD a b) : GreenDStar a b :=
  let ⟨_, hac, hcb⟩ := greenD_iff.mp h
  (GreenL.greenLStar hac).greenDStar.trans (GreenRStar.greenDStar hcb.greenRStar)

/-- In any regular semigroup $S$, Green's relations $\mathcal{D}^*$ and $\mathcal{D}$ coincide. -/
theorem IsRegular.greenDStar_iff_greenD (hS : IsRegular S) {a b : S} :
    GreenDStar a b ↔ GreenD a b := by
  refine ⟨fun h ↦ ?_, GreenD.greenDStar⟩
  induction h with
  | rel x y hxy =>
    exact hxy.elim (fun hL ↦ ((IsRegular.greenLStar_iff_greenL hS).mp hL).greenD)
      (fun hR ↦ (hS.greenRStar_iff_greenR.mp hR).greenD)
  | refl x => exact GreenD.refl x
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Least-equivalence characterization of `PaperLib.Semigroup.GreenDStar`:
$a \mathrel{\mathcal{D}^*} b$ holds iff every equivalence relation on $S$ containing both
$\mathcal{L}^*$ and $\mathcal{R}^*$ relates $a$ and $b$. -/
theorem greenDStar_iff_forall_equivalence {a b : S} :
    GreenDStar a b ↔ ∀ r : S → S → Prop, Equivalence r →
      (∀ ⦃x y : S⦄, GreenLStar x y → r x y) →
      (∀ ⦃x y : S⦄, GreenRStar x y → r x y) → r a b := by
  refine ⟨fun h r hr hL hR ↦ ?_, fun h ↦
    h GreenDStar greenDStar_equivalence (fun _ _ hxy ↦ hxy.greenDStar)
      (fun _ _ hxy ↦ GreenRStar.greenDStar hxy)⟩
  induction h with
  | rel x y hxy => exact hxy.elim (@hL x y) (@hR x y)
  | refl x => exact hr.refl x
  | symm _ _ _ ih => exact hr.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact hr.trans ih₁ ih₂

/-- Three-step $\mathcal{R}^* \circ \mathcal{L}^* \circ \mathcal{R}^*$ chain constructor for
`PaperLib.Semigroup.GreenDStar`. -/
theorem greenDStar_of_greenRStar_greenLStar_greenRStar {a b c d : S}
    (hac : GreenRStar a c) (hcd : GreenLStar c d) (hdb : GreenRStar d b) : GreenDStar a b :=
  ((GreenRStar.greenDStar hac).trans hcd.greenDStar).trans (GreenRStar.greenDStar hdb)

/-- Three-step $\mathcal{L}^* \circ \mathcal{R}^* \circ \mathcal{L}^*$ chain constructor for
`PaperLib.Semigroup.GreenDStar`. -/
theorem greenDStar_of_greenLStar_greenRStar_greenLStar {a b c d : S}
    (hac : GreenLStar a c) (hcd : GreenRStar c d) (hdb : GreenLStar d b) : GreenDStar a b :=
  (hac.greenDStar.trans (GreenRStar.greenDStar hcd)).trans hdb.greenDStar

/-- Passing to `MulOpposite` preserves `PaperLib.Semigroup.GreenDStar`. -/
@[grind =]
theorem greenDStar_op_iff {a b : S} :
    GreenDStar (MulOpposite.op a) (MulOpposite.op b) ↔ GreenDStar a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine greenDStar_iff_forall_equivalence.mp h
      (fun x y : Sᵐᵒᵖ ↦ GreenDStar x.unop y.unop)
      ⟨fun x ↦ GreenDStar.refl x.unop, fun hxy ↦ hxy.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ ?_ ?_
    · intro x y hxy
      exact GreenRStar.greenDStar (greenLStar_op_iff_greenRStar.mp
        (by simpa only [MulOpposite.op_unop] using hxy))
    · intro x y hxy
      exact (greenRStar_op_iff_greenLStar.mp
        (by simpa only [MulOpposite.op_unop] using hxy)).greenDStar
  · induction h with
    | rel x y hxy =>
      exact hxy.elim (fun hL ↦ GreenRStar.greenDStar (greenRStar_op_iff_greenLStar.mpr hL))
        (fun hR ↦ (greenLStar_op_iff_greenRStar.mpr hR).greenDStar)
    | refl x => exact GreenDStar.refl (MulOpposite.op x)
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end GreenHStarAndDStar

/-- Injective multiplicative homomorphisms reflect `PaperLib.Semigroup.GreenHStar`. -/
theorem greenHStar_of_injective_map {S T : Type*} [Semigroup S] [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f) {a b : S} (h : GreenHStar (f a) (f b)) :
    GreenHStar a b :=
  ⟨greenLStar_of_injective_map hf h.greenLStar, greenRStar_of_injective_map hf h.greenRStar⟩

end PaperLib.Semigroup

namespace PaperLib

/-- Multiplicative equivalences preserve and reflect `PaperLib.Semigroup.GreenHStar`. -/
@[grind =]
theorem MulEquiv.greenHStar_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    {a b : S} : PaperLib.Semigroup.GreenHStar (e a) (e b) ↔ PaperLib.Semigroup.GreenHStar a b :=
  and_congr (MulEquiv.greenLStar_iff e) e.greenRStar_iff

private lemma map_greenDStar_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    {a b : S} (h : PaperLib.Semigroup.GreenDStar a b) :
    PaperLib.Semigroup.GreenDStar (e a) (e b) := by
  induction h with
  | rel x y hxy =>
    exact hxy.elim (fun hL ↦ ((MulEquiv.greenLStar_iff e).mpr hL).greenDStar)
      (fun hR ↦ PaperLib.Semigroup.GreenRStar.greenDStar (e.greenRStar_iff.mpr hR))
  | refl x => exact PaperLib.Semigroup.GreenDStar.refl (e x)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Multiplicative equivalences preserve and reflect `PaperLib.Semigroup.GreenDStar`. -/
@[grind =]
theorem MulEquiv.greenDStar_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    {a b : S} : PaperLib.Semigroup.GreenDStar (e a) (e b) ↔ PaperLib.Semigroup.GreenDStar a b :=
  ⟨fun h ↦ by simpa only [MulEquiv.symm_apply_apply] using map_greenDStar_of_mulEquiv e.symm h,
    map_greenDStar_of_mulEquiv e⟩

end PaperLib

namespace PaperLib.Semigroup

/-! ### 4. Separation Witnesses on `Multiplicative ℕ` -/

/-- In `Multiplicative ℕ`, $\mathcal{L}^*$ strictly contains $\mathcal{L}$. -/
theorem exists_greenLStar_and_not_greenL :
    ∃ a b : Multiplicative ℕ, GreenLStar a b ∧ ¬ GreenL a b := by
  refine ⟨Multiplicative.ofAdd (0 : ℕ), Multiplicative.ofAdd (1 : ℕ), ?_, fun hL ↦ ?_⟩
  · rw [greenLStar_monoid_iff]
    intro x y
    simp only [mul_left_cancel_iff]
  · obtain ⟨u, hu⟩ := (greenL_monoid_iff.mp hL).1
    have hadd : Multiplicative.toAdd u + 1 = 0 := congrArg Multiplicative.toAdd hu
    omega

/-- In `Multiplicative ℕ`, $\mathcal{H}^*$ strictly contains $\mathcal{H}$. -/
theorem exists_greenHStar_and_not_greenH :
    ∃ a b : Multiplicative ℕ, GreenHStar a b ∧ ¬ GreenH a b := by
  refine ⟨Multiplicative.ofAdd (0 : ℕ), Multiplicative.ofAdd (1 : ℕ), ⟨?_, ?_⟩, fun hH ↦ ?_⟩
  · rw [greenLStar_monoid_iff]
    intro x y
    simp only [mul_left_cancel_iff]
  · rw [greenRStar_monoid_iff]
    intro x y
    simp only [mul_right_cancel_iff]
  · obtain ⟨u, hu⟩ := (greenL_monoid_iff.mp hH.greenL).1
    have hadd : Multiplicative.toAdd u + 1 = 0 := congrArg Multiplicative.toAdd hu
    omega

/-- In `Multiplicative ℕ`, $\mathcal{D}^*$ strictly contains $\mathcal{D}$. -/
theorem exists_greenDStar_and_not_greenD :
    ∃ a b : Multiplicative ℕ, GreenDStar a b ∧ ¬ GreenD a b := by
  refine ⟨Multiplicative.ofAdd (0 : ℕ), Multiplicative.ofAdd (1 : ℕ), ?_, fun hD ↦ ?_⟩
  · refine GreenLStar.greenDStar ?_
    rw [greenLStar_monoid_iff]
    intro x y
    simp only [mul_left_cancel_iff]
  · obtain ⟨u, v, huv⟩ := (greenJ_monoid_iff.mp hD.greenJ).1
    have hadd : Multiplicative.toAdd u + 1 + Multiplicative.toAdd v = 0 :=
      congrArg Multiplicative.toAdd huv
    omega

end PaperLib.Semigroup

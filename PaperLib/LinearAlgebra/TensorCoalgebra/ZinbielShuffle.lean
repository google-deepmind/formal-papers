module

public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Prepend

/-!
# Free Zinbiel Half-Shuffles, Shuffle Multiplication, and Word-Reversal Antipode

This module constructs Loday's recursive left half-shuffle Zinbiel operation on reduced tensor
words `TauCeti.ReducedTensorWords R M` and the unital shuffle multiplication on full tensor words
`TauCeti.TensorWords R M`, proves the universal property of `ReducedTensorWords R M` as the free
Zinbiel $R$-algebra on $M$, establishes commutativity, associativity, counit compatibility, and
letterwise functoriality of `shuffleMul`, and defines the unsigned word-reversal involution and
signed word-reversal linear antipode on `TensorWords R M` together with its involution, counit,
functoriality, and coalgebra anti-endomorphism laws.

## Main declarations

- `TauCeti.ReducedTensorWords.halfShuffle`, `TauCeti.TensorWords.shuffleMul`,
  `TauCeti.TensorWords.shuffleMul_ofLetter_fin_two_ne_mul`:
  $R$-bilinear left half-shuffle ($\prec$) on `ReducedTensorWords R M`, unital shuffle product
  ($\mathbin{\sqcup}$) on `TensorWords R M`, and separation from concatenation on $\mathbb{Z}^2$.
- `TauCeti.ReducedTensorWords.isZinbielOp_halfShuffle`,
  `TauCeti.ReducedTensorWords.freeZinbielAlgebra`, `TauCeti.ReducedTensorWords.zinbielLift`,
  `TauCeti.ReducedTensorWords.zinbielLift_unique`, `TauCeti.ReducedTensorWords.zinbielLiftEquiv`:
  Zinbiel identity, free Zinbiel $R$-algebra $\mathcal{Z}_{\mathrm{free}}(M)$, universal lifting
  morphism, uniqueness, and
  $\mathrm{Hom}_{\mathrm{Zinb}}(\mathcal{Z}_{\mathrm{free}}(M), A) \simeq \mathrm{Hom}_R(M, A)$.
- `TauCeti.TensorWords.reverse`, `TauCeti.TensorWords.antipode`,
  `TauCeti.TensorWords.antipode_comp_antipode`, `TauCeti.TensorWords.counit_comp_antipode`,
  `TauCeti.TensorWords.deconcatenation_comp_antipode`, `TauCeti.TensorWords.map_comp_antipode`:
  unsigned word-reversal involution and signed word-reversal linear antipode $S^c$ on
  `TensorWords R M`.
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace TauCeti

/-! ### 1. Half-shuffle on `ReducedTensorWords` and free Zinbiel universal property -/

namespace ReducedTensorWords

section HalfShuffleSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

private noncomputable def halfShuffleCompAux :
    (p q : ℕ) → TensorPower R (p + 1) M →ₗ[R] TensorPower R (q + 1) M →ₗ[R] ReducedTensorWords R M
  | 0, q =>
      (prepend R M).compl₁₂ (TauCeti.TensorPower.oneEquiv R M).toLinearMap
        (of R M ⟨q + 1, Nat.succ_pos q⟩)
  | p + 1, q =>
      let inner := halfShuffleCompAux p q + (halfShuffleCompAux q p).flip
      TensorProduct.lift
        (LinearMap.mk₂ R
          (fun x1 xp ↦ prepend R M (TauCeti.TensorPower.oneEquiv R M x1) ∘ₗ inner xp)
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply])
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply])
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply])
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
            simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply])) ∘ₗ
        TensorPower.splitAt R M (p + 2) 1 (by omega)
termination_by p q => p + q

private lemma halfShuffleCompAux_succ_tprod (p q : ℕ) (x : Fin (p + 2) → M)
    (y : TensorPower R (q + 1) M) :
    halfShuffleCompAux R M (p + 1) q (PiTensorProduct.tprod R x) y =
      prepend R M (x 0)
        (halfShuffleCompAux R M p q (PiTensorProduct.tprod R (Fin.tail x)) y +
          halfShuffleCompAux R M q p y (PiTensorProduct.tprod R (Fin.tail x))) := by
  have hfn := congrArg (fun f : TensorPower R (p + 2) M →ₗ[R] TensorPower R (q + 1) M →ₗ[R]
      ReducedTensorWords R M ↦ f (PiTensorProduct.tprod R x) y)
    (by rw [halfShuffleCompAux] : halfShuffleCompAux R M (p + 1) q = _)
  rw [hfn, LinearMap.comp_apply, TensorPower.splitAt_tprod, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, LinearMap.comp_apply, TauCeti.TensorPower.oneEquiv_tprod,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.flip_apply]
  have hx0 : x (Fin.castLE (by omega) (0 : Fin 1)) = x 0 := rfl
  have hxt : (fun j : Fin (p + 2 - 1) ↦ x ⟨1 + j.val, by omega⟩) = Fin.tail x :=
    funext fun j ↦ congrArg x (Fin.ext (Nat.add_comm 1 j.val))
  rw [hx0, hxt]

private noncomputable def halfShuffleComp (m n : {k : ℕ // 0 < k}) :
    TensorPower R m.val M →ₗ[R] TensorPower R n.val M →ₗ[R] ReducedTensorWords R M :=
  (halfShuffleCompAux R M (m.val - 1) (n.val - 1)).compl₁₂
    (TensorPower.cast R M (Nat.sub_add_cancel m.property).symm).toLinearMap
    (TensorPower.cast R M (Nat.sub_add_cancel n.property).symm).toLinearMap

/-- Loday's $R$-bilinear left half-shuffle ($\prec$) on `ReducedTensorWords R M`, characterized
recursively by `ofLetter a ≺ v = prepend a v` and `prepend a u ≺ v = prepend a (u ≺ v + v ≺ u)`. -/
noncomputable def halfShuffle :
    ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M :=
  DirectSum.toModule R {k : ℕ // 0 < k} _ fun m ↦
    (DirectSum.toModule R {k : ℕ // 0 < k} _ fun n ↦ (halfShuffleComp R M m n).flip).flip

variable {R M}

private lemma halfShuffle_of_of (m n : {k : ℕ // 0 < k})
    (x : TensorPower R m.val M) (y : TensorPower R n.val M) :
    halfShuffle R M (of R M m x) (of R M n y) = halfShuffleComp R M m n x y := by simp [halfShuffle]

/-- Left half-shuffle with a single letter on the left prepends that letter. -/
@[simp, grind =]
theorem halfShuffle_ofLetter_left (a : M) (v : ReducedTensorWords R M) :
    halfShuffle R M (ofLetter R M a) v = prepend R M a v := by
  suffices h : halfShuffle R M (ofLetter R M a) = prepend R M a from LinearMap.congr_fun h v
  refine linearMap_ext R M fun n y ↦ ?_
  rw [ofLetter_eq_of_tprod, halfShuffle_of_of]
  simp only [halfShuffleComp, LinearMap.compl₁₂_apply, Positive.val_one,
    LinearEquiv.coe_toLinearMap, TensorPower.cast_tprod]
  change halfShuffleCompAux R M 0 (n.val - 1) _ _ = _
  rw [halfShuffleCompAux]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap]
  rw [TauCeti.TensorPower.oneEquiv_tprod]
  exact congrArg (prepend R M a) (of_tprod_congr R M _ (Nat.sub_add_cancel n.property) fun _ ↦ rfl)

/-- On two single letters, the left half-shuffle produces the two-letter word `a ⊗ b`. -/
theorem halfShuffle_ofLetter_ofLetter (a b : M) :
    halfShuffle R M (ofLetter R M a) (ofLetter R M b) = prepend R M a (ofLetter R M b) :=
  halfShuffle_ofLetter_left a (ofLetter R M b)

/-- Left half-shuffle recursion on a prepended reduced tensor word:
`(a · u) ≺ v = a · (u ≺ v + v ≺ u)`. -/
@[simp, grind =]
theorem halfShuffle_prepend_left (a : M) (u v : ReducedTensorWords R M) :
    halfShuffle R M (prepend R M a u) v =
      prepend R M a (halfShuffle R M u v + halfShuffle R M v u) := by
  let rhs := (halfShuffle R M + (halfShuffle R M).flip).compr₂ (prepend R M a)
  suffices h : halfShuffle R M ∘ₗ prepend R M a = rhs by
    simpa only [LinearMap.comp_apply, rhs, LinearMap.compr₂_apply, LinearMap.add_apply,
      LinearMap.flip_apply] using LinearMap.congr_fun (LinearMap.congr_fun h u) v
  refine linearMap_ext R M fun ⟨mv, mp⟩ x ↦ linearMap_ext R M fun ⟨nv, np⟩ y ↦ ?_
  simp only [LinearMap.comp_apply, rhs, LinearMap.compr₂_apply, LinearMap.add_apply,
    LinearMap.flip_apply]
  rw [prepend_of_tprod, halfShuffle_of_of, halfShuffle_of_of, halfShuffle_of_of]
  obtain ⟨pm1, hpm1⟩ : ∃ pm1, mv = pm1 + 1 := ⟨mv - 1, (Nat.sub_add_cancel mp).symm⟩
  obtain ⟨qn1, hqn1⟩ : ∃ qn1, nv = qn1 + 1 := ⟨nv - 1, (Nat.sub_add_cancel np).symm⟩
  subst hpm1 hqn1
  dsimp only at x y ⊢
  simp only [halfShuffleComp, TensorPower.cast_refl, LinearEquiv.refl_toLinearMap,
    LinearMap.compl₁₂_id_id]
  change halfShuffleCompAux R M (pm1 + 1) qn1 (PiTensorProduct.tprod R (Fin.cons a x))
      (PiTensorProduct.tprod R y) =
    prepend R M a
      (halfShuffleCompAux R M pm1 qn1 (PiTensorProduct.tprod R x) (PiTensorProduct.tprod R y) +
        halfShuffleCompAux R M qn1 pm1 (PiTensorProduct.tprod R y) (PiTensorProduct.tprod R x))
  rw [halfShuffleCompAux_succ_tprod, Fin.cons_zero, Fin.tail_cons]

private lemma of_one_tprod_eq_ofLetter {pp : 0 < 1} (x : Fin 1 → M) :
    of R M ⟨1, pp⟩ (PiTensorProduct.tprod R x) = ofLetter R M (x 0) := by
  rw [ofLetter_eq_of_tprod]
  exact of_tprod_congr R M _ rfl fun i ↦ by rw [Fin.fin_one_eq_zero i]

private lemma of_succ_succ_tprod_eq_prepend {pm1 : ℕ} {pp : 0 < pm1 + 2} (x : Fin (pm1 + 2) → M) :
    of R M ⟨pm1 + 2, pp⟩ (PiTensorProduct.tprod R x) =
      prepend R M (x 0)
        (of R M ⟨pm1 + 1, Nat.succ_pos pm1⟩ (PiTensorProduct.tprod R (Fin.tail x))) := by
  rw [prepend_of_tprod]
  exact of_tprod_congr R M _ rfl fun i ↦ congrFun (Fin.cons_self_tail x).symm i

private lemma tensorPower_mem_submodule {k : ℕ} (S : Submodule R (TensorPower R k M))
    (ht : ∀ fx : Fin k → M, PiTensorProduct.tprod R fx ∈ S) (z : TensorPower R k M) : z ∈ S := by
  have hle : (⊤ : Submodule R (TensorPower R k M)) ≤ S := by
    rw [← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
    rintro _ ⟨fx, rfl⟩; exact ht fx
  exact hle Submodule.mem_top

private lemma prepend_mem_range_of (a : M) {n : {k : ℕ // 0 < k}} {w : ReducedTensorWords R M}
    (hw : w ∈ LinearMap.range (of R M n)) :
    prepend R M a w ∈ LinearMap.range (of R M ⟨n.val + 1, by omega⟩) := by
  rcases hw with ⟨z, rfl⟩
  refine tensorPower_mem_submodule
    ((LinearMap.range (of R M ⟨n.val + 1, by omega⟩)).comap (prepend R M a ∘ₗ of R M n))
    (fun y ↦ ?_) z
  simp only [Submodule.mem_comap, LinearMap.comp_apply, prepend_of_tprod]
  exact LinearMap.mem_range_self _ _

private lemma range_of_eq_of_val_eq {m n : {k : ℕ // 0 < k}} (h : m.val = n.val) :
    LinearMap.range (of R M m) = LinearMap.range (of R M n) := by cases Subtype.ext h; rfl

private lemma halfShuffle_tprod_mem_range_of :
    ∀ (s : ℕ) (p q : {k : ℕ // 0 < k}), p.val + q.val = s →
      ∀ (x : Fin p.val → M) (y : Fin q.val → M),
        halfShuffle R M (of R M p (PiTensorProduct.tprod R x))
            (of R M q (PiTensorProduct.tprod R y)) ∈
          LinearMap.range (of R M ⟨p.val + q.val, Nat.add_pos_left p.property q.val⟩) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rintro ⟨pv, pp⟩ ⟨qv, qp⟩ hs x y
    dsimp only at hs x y ⊢
    obtain ⟨pm1, rfl⟩ : ∃ pm1, pv = pm1 + 1 := ⟨pv - 1, (Nat.sub_add_cancel pp).symm⟩
    rcases pm1 with _ | pm1
    · rw [of_one_tprod_eq_ofLetter, halfShuffle_ofLetter_left, prepend_of_tprod,
        ← range_of_eq_of_val_eq (m := ⟨qv + 1, by omega⟩) (n := ⟨1 + qv, by omega⟩)
          (Nat.add_comm qv 1)]
      exact LinearMap.mem_range_self _ _
    · rw [of_succ_succ_tprod_eq_prepend, halfShuffle_prepend_left]
      have h1 := ih (pm1 + 1 + qv) (by omega) ⟨pm1 + 1, Nat.succ_pos pm1⟩ ⟨qv, qp⟩ rfl
        (Fin.tail x) y
      have h2 := ih (qv + (pm1 + 1)) (by omega) ⟨qv, qp⟩ ⟨pm1 + 1, Nat.succ_pos pm1⟩ rfl
        y (Fin.tail x)
      dsimp only at h1 h2
      rw [range_of_eq_of_val_eq (m := ⟨qv + (pm1 + 1), by omega⟩)
        (n := ⟨pm1 + 1 + qv, by omega⟩) (Nat.add_comm qv (pm1 + 1))] at h2
      have hprep := prepend_mem_range_of (x 0) (add_mem h1 h2)
      dsimp only at hprep
      have hlen : pm1 + 1 + qv + 1 = pm1 + 2 + qv := by omega
      rwa [range_of_eq_of_val_eq (m := ⟨pm1 + 1 + qv + 1, by omega⟩)
        (n := ⟨pm1 + 2 + qv, by omega⟩) hlen] at hprep

/-- Degree homogeneity of `ReducedTensorWords.halfShuffle`: the half-shuffle of a length-$p$
homogeneous tensor word and a length-$q$ homogeneous tensor word has length $p + q$. -/
theorem halfShuffle_of_mem_range_of (p q : {k : ℕ // 0 < k})
    (x : TensorPower R p.val M) (y : TensorPower R q.val M) :
    halfShuffle R M (of R M p x) (of R M q y) ∈
      LinearMap.range (of R M ⟨p.val + q.val, Nat.add_pos_left p.property q.val⟩) := by
  let target := LinearMap.range (of R M ⟨p.val + q.val, Nat.add_pos_left p.property q.val⟩)
  refine tensorPower_mem_submodule
    (target.comap ((halfShuffle R M).flip (of R M q y) ∘ₗ of R M p)) (fun fx ↦ ?_) x
  simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.flip_apply]
  refine tensorPower_mem_submodule
    (target.comap (halfShuffle R M (of R M p (PiTensorProduct.tprod R fx)) ∘ₗ of R M q))
    (fun fy ↦ halfShuffle_tprod_mem_range_of (p.val + q.val) p q rfl fx fy) y

private lemma halfShuffle_zinbiel_tprod :
    ∀ (s : ℕ) (p q r : {k : ℕ // 0 < k}), p.val + q.val + r.val = s →
      ∀ (x : Fin p.val → M) (y : Fin q.val → M) (z : Fin r.val → M),
        halfShuffle R M
          (halfShuffle R M (of R M p (PiTensorProduct.tprod R x))
            (of R M q (PiTensorProduct.tprod R y)))
          (of R M r (PiTensorProduct.tprod R z)) =
        halfShuffle R M (of R M p (PiTensorProduct.tprod R x))
          (halfShuffle R M (of R M q (PiTensorProduct.tprod R y))
              (of R M r (PiTensorProduct.tprod R z)) +
            halfShuffle R M (of R M r (PiTensorProduct.tprod R z))
              (of R M q (PiTensorProduct.tprod R y))) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rintro ⟨pv, pp⟩ q r hs x y z
    dsimp only at hs x
    obtain ⟨pm1, rfl⟩ : ∃ pm1, pv = pm1 + 1 := ⟨pv - 1, (Nat.sub_add_cancel pp).symm⟩
    rcases pm1 with _ | pm1
    · rw [of_one_tprod_eq_ofLetter, halfShuffle_ofLetter_left, halfShuffle_prepend_left,
        halfShuffle_ofLetter_left]
    · rw [of_succ_succ_tprod_eq_prepend, halfShuffle_prepend_left, halfShuffle_prepend_left,
        halfShuffle_prepend_left]
      congr 1
      let p' : {k : ℕ // 0 < k} := ⟨pm1 + 1, Nat.succ_pos pm1⟩
      have h1 := ih (pm1 + 1 + q.val + r.val) (by omega) p' q r rfl (Fin.tail x) y z
      have h2 := ih (q.val + (pm1 + 1) + r.val) (by omega) q p' r rfl y (Fin.tail x) z
      have h3 := ih (r.val + (pm1 + 1) + q.val) (by omega) r p' q rfl z (Fin.tail x) y
      have h4 := ih (r.val + q.val + (pm1 + 1)) (by omega) r q p' rfl z y (Fin.tail x)
      have h5 := ih (q.val + r.val + (pm1 + 1)) (by omega) q r p' rfl y z (Fin.tail x)
      dsimp only [p'] at h1 h2 h3 h4 h5
      rw [map_add (halfShuffle R M), LinearMap.add_apply,
        map_add (halfShuffle R M), LinearMap.add_apply, h1, h2, h4, h5]
      simp only [map_add]
      abel

private lemma halfShuffle_bilinear_ext {N : Type*} [AddCommMonoid N] [Module R N]
    {L₁ L₂ : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M →ₗ[R] N}
    (hpure : ∀ (p : {k : ℕ // 0 < k}) (fx : Fin p.val → M) (q : {k : ℕ // 0 < k})
      (fy : Fin q.val → M),
      L₁ (of R M p (PiTensorProduct.tprod R fx)) (of R M q (PiTensorProduct.tprod R fy)) =
        L₂ (of R M p (PiTensorProduct.tprod R fx)) (of R M q (PiTensorProduct.tprod R fy)))
    (x y : ReducedTensorWords R M) : L₁ x y = L₂ x y :=
  LinearMap.congr_fun
    (LinearMap.congr_fun
      (linearMap_ext R M fun p fx ↦ linearMap_ext R M fun q fy ↦ hpure p fx q fy) x) y

variable (R M) in
/-- Loday's left half-shuffle `ReducedTensorWords.halfShuffle R M` satisfies the Zinbiel (dual
Leibniz) identity $(x \prec y) \prec z = x \prec (y \prec z + z \prec y)$. -/
theorem isZinbielOp_halfShuffle : IsZinbielOp (halfShuffle R M) := by
  intro x y z
  let lhs := LinearMap.mk₂ R (fun x y ↦ halfShuffle R M (halfShuffle R M x y) z)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
  let mid : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M :=
    (halfShuffle R M + (halfShuffle R M).flip).flip z
  refine halfShuffle_bilinear_ext (L₁ := lhs) (L₂ := (halfShuffle R M).compl₂ mid)
    (fun p fx q fy ↦ ?_) x y
  simp only [lhs, mid, LinearMap.mk₂_apply, LinearMap.compl₂_apply, LinearMap.flip_apply,
    LinearMap.add_apply]
  suffices hz :
      (halfShuffle R M (halfShuffle R M (of R M p (PiTensorProduct.tprod R fx))
        (of R M q (PiTensorProduct.tprod R fy))) :
          ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) =
      halfShuffle R M (of R M p (PiTensorProduct.tprod R fx)) ∘ₗ
        (halfShuffle R M (of R M q (PiTensorProduct.tprod R fy)) +
          (halfShuffle R M).flip (of R M q (PiTensorProduct.tprod R fy))) from
    LinearMap.congr_fun hz z
  refine linearMap_ext R M fun r fz ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply]
  exact halfShuffle_zinbiel_tprod (p.val + q.val + r.val) p q r rfl fx fy fz

variable (R M) in
/-- The free Zinbiel $R$-algebra structure $\mathcal{Z}_{\mathrm{free}}(M)$ on
`ReducedTensorWords R M` with binary operation `ReducedTensorWords.halfShuffle R M`. -/
@[expose]
noncomputable def freeZinbielAlgebra : ZinbielAlgebra R (ReducedTensorWords R M) :=
  ZinbielAlgebra.ofIsZinbielOp (halfShuffle R M) (isZinbielOp_halfShuffle R M)

/-- Definitional formula for `freeZinbielAlgebra R M` via `ZinbielAlgebra.ofIsZinbielOp`. -/
theorem freeZinbielAlgebra_def :
    freeZinbielAlgebra R M =
      ZinbielAlgebra.ofIsZinbielOp (halfShuffle R M) (isZinbielOp_halfShuffle R M) := rfl

/-- The Zinbiel binary operation of `freeZinbielAlgebra R M` is `halfShuffle R M`. -/
@[simp, grind =]
theorem freeZinbielAlgebra_prec : (freeZinbielAlgebra R M).prec = halfShuffle R M := rfl

/-- Total symmetrized multiplication on `freeZinbielAlgebra R M` maps length-$p$ and length-$q$
words into length $p + q$. -/
theorem totalMul_freeZinbielAlgebra_of_mem_range_of (p q : {k : ℕ // 0 < k})
    (x : TensorPower R p.val M) (y : TensorPower R q.val M) :
    (freeZinbielAlgebra R M).totalMul (of R M p x) (of R M q y) ∈
      LinearMap.range (of R M ⟨p.val + q.val, Nat.add_pos_left p.property q.val⟩) := by
  rw [ZinbielAlgebra.totalMul_apply, freeZinbielAlgebra_prec]
  have h2 := halfShuffle_of_mem_range_of q p y x
  rw [range_of_eq_of_val_eq (m := ⟨q.val + p.val, Nat.add_pos_left q.property p.val⟩)
    (n := ⟨p.val + q.val, Nat.add_pos_left p.property q.val⟩) (Nat.add_comm q.val p.val)] at h2
  exact add_mem (halfShuffle_of_mem_range_of p q x y) h2

/-- Total symmetrized multiplication on two single letters in `freeZinbielAlgebra R M` equals the
sum of the two two-letter words `a ⊗ b + b ⊗ a`. -/
theorem totalMul_freeZinbielAlgebra_ofLetter (a b : M) :
    (freeZinbielAlgebra R M).totalMul (ofLetter R M a) (ofLetter R M b) =
      of R M (2 : ℕ+) (PiTensorProduct.tprod R ![a, b] + PiTensorProduct.tprod R ![b, a]) := by
  rw [ZinbielAlgebra.totalMul_apply, freeZinbielAlgebra_prec,
    halfShuffle_ofLetter_ofLetter, halfShuffle_ofLetter_ofLetter,
    prepend_ofLetter, prepend_ofLetter, map_add]

/-- Letterwise functoriality of `ReducedTensorWords.halfShuffle`: `map f` is a Zinbiel
homomorphism for any $R$-linear map `f : M →ₗ[R] N`. -/
theorem map_halfShuffle {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (x y : ReducedTensorWords R M) :
    ReducedTensorWords.map (R := R) f (halfShuffle R M x y) =
      halfShuffle R N (ReducedTensorWords.map (R := R) f x)
        (ReducedTensorWords.map (R := R) f y) := by
  refine halfShuffle_bilinear_ext
    (L₁ := (halfShuffle R M).compr₂ (ReducedTensorWords.map (R := R) f))
    (L₂ := (halfShuffle R N).compl₁₂ (ReducedTensorWords.map (R := R) f)
      (ReducedTensorWords.map (R := R) f))
    (fun p fx q fy ↦ ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  suffices hpure : ∀ (s : ℕ) (p q : {k : ℕ // 0 < k}), p.val + q.val = s →
      ∀ (fx : Fin p.val → M) (fy : Fin q.val → M),
        ReducedTensorWords.map (R := R) f
          (halfShuffle R M (of R M p (PiTensorProduct.tprod R fx))
            (of R M q (PiTensorProduct.tprod R fy))) =
        halfShuffle R N
          (ReducedTensorWords.map (R := R) f (of R M p (PiTensorProduct.tprod R fx)))
          (ReducedTensorWords.map (R := R) f (of R M q (PiTensorProduct.tprod R fy))) from
    hpure (p.val + q.val) p q rfl fx fy
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rintro ⟨pv, pp⟩ q hs fx fy
    dsimp only at hs fx
    obtain ⟨pm1, rfl⟩ : ∃ pm1, pv = pm1 + 1 := ⟨pv - 1, (Nat.sub_add_cancel pp).symm⟩
    rcases pm1 with _ | pm1
    · rw [of_one_tprod_eq_ofLetter, map_ofLetter, halfShuffle_ofLetter_left,
        halfShuffle_ofLetter_left, map_prepend]
    · let p' : {k : ℕ // 0 < k} := ⟨pm1 + 1, Nat.succ_pos pm1⟩
      have ih1 := ih (pm1 + 1 + q.val) (by omega) p' q rfl (Fin.tail fx) fy
      have ih2 := ih (q.val + (pm1 + 1)) (by omega) q p' rfl fy (Fin.tail fx)
      dsimp only [p'] at ih1 ih2
      rw [of_succ_succ_tprod_eq_prepend, map_prepend, halfShuffle_prepend_left,
        halfShuffle_prepend_left, map_prepend, map_add, ih1, ih2]

end HalfShuffleSemiring

section FreeZinbielUniversal

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid A] [Module R A]

private noncomputable def zinbielLiftCompAux (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) :
    (p : ℕ) → TensorPower R (p + 1) M →ₗ[R] A
  | 0 => f ∘ₗ (TauCeti.TensorPower.oneEquiv R M).toLinearMap
  | p + 1 =>
      TensorProduct.lift
        (Z.prec.compl₁₂ (f ∘ₗ (TauCeti.TensorPower.oneEquiv R M).toLinearMap)
          (zinbielLiftCompAux Z f p)) ∘ₗ
        TensorPower.splitAt R M (p + 2) 1 (by omega)

private noncomputable def zinbielLiftLinear (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) :
    ReducedTensorWords R M →ₗ[R] A :=
  DirectSum.toModule R {k : ℕ // 0 < k} A fun n ↦
    zinbielLiftCompAux Z f (n.val - 1) ∘ₗ
      (TensorPower.cast R M (Nat.sub_add_cancel n.property).symm).toLinearMap

private lemma zinbielLiftLinear_ofLetter (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) (a : M) :
    zinbielLiftLinear Z f (ofLetter R M a) = f a := by
  rw [ofLetter_eq_of_tprod, zinbielLiftLinear, toModule_of, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorPower.cast_tprod]
  change zinbielLiftCompAux Z f 0 _ = f a
  rw [zinbielLiftCompAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TauCeti.TensorPower.oneEquiv_tprod]
  rfl

private lemma zinbielLiftLinear_prepend (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A)
    (a : M) (w : ReducedTensorWords R M) :
    zinbielLiftLinear Z f (prepend R M a w) = Z.prec (f a) (zinbielLiftLinear Z f w) := by
  suffices h : zinbielLiftLinear Z f ∘ₗ prepend R M a =
      Z.prec (f a) ∘ₗ zinbielLiftLinear Z f from LinearMap.congr_fun h w
  refine linearMap_ext R M fun ⟨nv, np⟩ x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, prepend_of_tprod,
    zinbielLiftLinear, toModule_of, toModule_of]
  obtain ⟨pm1, hpm1⟩ : ∃ pm1, nv = pm1 + 1 := ⟨nv - 1, (Nat.sub_add_cancel np).symm⟩
  subst hpm1
  dsimp only at x ⊢
  simp only [TensorPower.cast_refl, LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
  change zinbielLiftCompAux Z f (pm1 + 1) (PiTensorProduct.tprod R (Fin.cons a x)) =
    Z.prec (f a) (zinbielLiftCompAux Z f pm1 (PiTensorProduct.tprod R x))
  rw [zinbielLiftCompAux, LinearMap.comp_apply, TensorPower.splitAt_tprod,
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TauCeti.TensorPower.oneEquiv_tprod]
  congr 1; congr 1; congr 1
  funext j
  have hj : (⟨1 + j.val, by have := j.isLt; omega⟩ : Fin (pm1 + 2)) = j.succ :=
    Fin.ext (Nat.add_comm 1 j.val)
  rw [hj, Fin.cons_succ]

private lemma isZinbielHom_zinbielLiftLinear (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) :
    IsZinbielHom (freeZinbielAlgebra R M).prec Z.prec (zinbielLiftLinear Z f) := by
  intro x y
  rw [freeZinbielAlgebra_prec]
  refine halfShuffle_bilinear_ext
    (L₁ := (halfShuffle R M).compr₂ (zinbielLiftLinear Z f))
    (L₂ := Z.prec.compl₁₂ (zinbielLiftLinear Z f) (zinbielLiftLinear Z f))
    (fun p fx q fy ↦ ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  suffices hpure : ∀ (s : ℕ) (p q : {k : ℕ // 0 < k}), p.val + q.val = s →
      ∀ (fx : Fin p.val → M) (fy : Fin q.val → M),
        zinbielLiftLinear Z f
          (halfShuffle R M (of R M p (PiTensorProduct.tprod R fx))
            (of R M q (PiTensorProduct.tprod R fy))) =
        Z.prec (zinbielLiftLinear Z f (of R M p (PiTensorProduct.tprod R fx)))
          (zinbielLiftLinear Z f (of R M q (PiTensorProduct.tprod R fy))) from
    hpure (p.val + q.val) p q rfl fx fy
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rintro ⟨pv, pp⟩ q hs fx fy
    dsimp only at hs fx
    obtain ⟨pm1, rfl⟩ : ∃ pm1, pv = pm1 + 1 := ⟨pv - 1, (Nat.sub_add_cancel pp).symm⟩
    rcases pm1 with _ | pm1
    · rw [of_one_tprod_eq_ofLetter, halfShuffle_ofLetter_left, zinbielLiftLinear_prepend,
        zinbielLiftLinear_ofLetter]
    · let p' : {k : ℕ // 0 < k} := ⟨pm1 + 1, Nat.succ_pos pm1⟩
      have ih1 := ih (pm1 + 1 + q.val) (by omega) p' q rfl (Fin.tail fx) fy
      have ih2 := ih (q.val + (pm1 + 1)) (by omega) q p' rfl fy (Fin.tail fx)
      dsimp only [p'] at ih1 ih2
      rw [of_succ_succ_tprod_eq_prepend, halfShuffle_prepend_left, zinbielLiftLinear_prepend,
        zinbielLiftLinear_prepend, map_add, ih1, ih2, ← Z.prec_prec]

/-- Universal Zinbiel algebra homomorphism $\Phi_f : \mathcal{Z}_{\mathrm{free}}(M) \to Z$ lifting
any $R$-linear map $f : M \to_R A$ into a Zinbiel $R$-algebra $Z$ on $A$. -/
noncomputable def zinbielLift (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) :
    ZinbielHom (freeZinbielAlgebra R M) Z :=
  ZinbielHom.ofIsZinbielHom (zinbielLiftLinear Z f) (isZinbielHom_zinbielLiftLinear Z f)

/-- Evaluating `zinbielLift Z f` on a single letter `ofLetter R M a` recovers `f a`. -/
@[simp, grind =]
theorem zinbielLift_ofLetter (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) (a : M) :
    zinbielLift Z f (ofLetter R M a) = f a := zinbielLiftLinear_ofLetter Z f a

/-- Precomposing `zinbielLift Z f` with `ofLetter R M` recovers `f`. -/
@[simp, grind =]
theorem zinbielLift_comp_ofLetter (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) :
    (zinbielLift Z f).toLinearMap ∘ₗ ofLetter R M = f := LinearMap.ext (zinbielLift_ofLetter Z f)

/-- Evaluating `zinbielLift Z f` on `prepend R M a w` gives `Z.prec (f a) (zinbielLift Z f w)`. -/
@[simp, grind =]
theorem zinbielLift_prepend (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A)
    (a : M) (w : ReducedTensorWords R M) :
    zinbielLift Z f (prepend R M a w) = Z.prec (f a) (zinbielLift Z f w) :=
  zinbielLiftLinear_prepend Z f a w

/-- Evaluating `zinbielLift Z f` on `TensorWords.prepend R M a (reducedInclusion R M w)` gives
`Z.prec (f a) (zinbielLift Z f w)`. -/
@[grind =]
theorem zinbielLift_prepend_reducedInclusion (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A)
    (a : M) (w : ReducedTensorWords R M) :
    zinbielLift Z f (TensorWords.prepend R M a (TensorWords.reducedInclusion R M w)) =
      Z.prec (f a) (zinbielLift Z f w) := by
  rw [TensorWords.prepend_reducedInclusion, zinbielLift_prepend]

/-- Uniqueness of the universal Zinbiel lift: any Zinbiel homomorphism `Φ` from
`freeZinbielAlgebra R M` to `Z` satisfying `Φ.toLinearMap ∘ₗ ofLetter R M = f` equals
`zinbielLift Z f`. -/
theorem zinbielLift_unique {Z : ZinbielAlgebra R A} {f : M →ₗ[R] A}
    {Φ : ZinbielHom (freeZinbielAlgebra R M) Z}
    (hΦ : Φ.toLinearMap ∘ₗ ofLetter R M = f) : Φ = zinbielLift Z f := by
  apply ZinbielHom.ext
  suffices hlin : Φ.toLinearMap = (zinbielLift Z f).toLinearMap from
    fun x ↦ LinearMap.congr_fun hlin x
  refine linearMap_ext R M fun ⟨nv, np⟩ x ↦ ?_
  dsimp only at x ⊢
  obtain ⟨m, rfl⟩ : ∃ m, nv = m + 1 := ⟨nv - 1, (Nat.sub_add_cancel np).symm⟩
  induction m with
  | zero =>
    rw [of_one_tprod_eq_ofLetter, ← LinearMap.comp_apply, hΦ,
      ZinbielHom.toLinearMap_apply, zinbielLift_ofLetter]
  | succ m ih =>
    rw [of_succ_succ_tprod_eq_prepend, ← halfShuffle_ofLetter_left, ← freeZinbielAlgebra_prec,
      ZinbielHom.toLinearMap_apply, ZinbielHom.toLinearMap_apply, Φ.map_prec,
      (zinbielLift Z f).map_prec]
    have ha : Φ (ofLetter R M (x 0)) = f (x 0) := by
      rw [← ZinbielHom.toLinearMap_apply, ← LinearMap.comp_apply, hΦ]
    rw [ha, zinbielLift_ofLetter]
    exact congrArg (Z.prec (f (x 0))) (ih (Nat.succ_pos m) (Fin.tail x))

/-- Lifting the restriction `Φ.toLinearMap ∘ₗ ofLetter R M` of a Zinbiel homomorphism `Φ` recovers
`Φ`. -/
@[simp, grind =]
theorem zinbielLift_comp_ofLetter_self (Z : ZinbielAlgebra R A)
    (Φ : ZinbielHom (freeZinbielAlgebra R M) Z) :
    zinbielLift Z (Φ.toLinearMap ∘ₗ ofLetter R M) = Φ := (zinbielLift_unique rfl).symm

variable (R M) in
/-- Universal property of `freeZinbielAlgebra R M`: precomposition with single-letter inclusion
`ofLetter R M` defines a bijection between Zinbiel homomorphisms
`ZinbielHom (freeZinbielAlgebra R M) Z` and $R$-linear maps `M →ₗ[R] A`. -/
@[expose]
noncomputable def zinbielLiftEquiv (Z : ZinbielAlgebra R A) :
    ZinbielHom (freeZinbielAlgebra R M) Z ≃ (M →ₗ[R] A) where
  toFun Φ := Φ.toLinearMap ∘ₗ ofLetter R M
  invFun f := zinbielLift Z f
  left_inv Φ := zinbielLift_comp_ofLetter_self Z Φ
  right_inv f := zinbielLift_comp_ofLetter Z f

/-- Definitional unpacking of `zinbielLiftEquiv R M Z`. -/
theorem zinbielLiftEquiv_def (Z : ZinbielAlgebra R A) :
    zinbielLiftEquiv R M Z =
      ⟨fun Φ ↦ Φ.toLinearMap ∘ₗ ofLetter R M, fun f ↦ zinbielLift Z f,
        zinbielLift_comp_ofLetter_self Z, zinbielLift_comp_ofLetter Z⟩ := rfl

/-- Forward evaluation of `zinbielLiftEquiv R M Z` restricts `Φ` along `ofLetter R M`. -/
@[simp, grind =]
theorem zinbielLiftEquiv_apply (Z : ZinbielAlgebra R A)
    (Φ : ZinbielHom (freeZinbielAlgebra R M) Z) :
    zinbielLiftEquiv R M Z Φ = Φ.toLinearMap ∘ₗ ofLetter R M := rfl

/-- Inverse evaluation of `zinbielLiftEquiv R M Z` on `f : M →ₗ[R] A` yields `zinbielLift Z f`. -/
@[simp, grind =]
theorem zinbielLiftEquiv_symm_apply (Z : ZinbielAlgebra R A) (f : M →ₗ[R] A) :
    (zinbielLiftEquiv R M Z).symm f = zinbielLift Z f := rfl

end FreeZinbielUniversal

end ReducedTensorWords

/-! ### 2. Unital shuffle product on `TensorWords` -/

namespace TensorWords

section ShuffleSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Unital $R$-bilinear shuffle product ($\mathbin{\sqcup}$) on `TensorWords R M`, extending the
symmetrized Zinbiel multiplication `x ≺ y + y ≺ x` on `ReducedTensorWords R M` by making the empty
word `1` a two-sided identity. -/
@[expose]
noncomputable def shuffleMul :
    TensorWords R M →ₗ[R] TensorWords R M →ₗ[R] TensorWords R M :=
  LinearMap.mk₂ R
    (fun x y ↦
      counit R M x • y + counit R M y • reducedInclusion R M (reducedProjection R M x) +
        reducedInclusion R M
          ((ReducedTensorWords.freeZinbielAlgebra R M).totalMul
            (reducedProjection R M x) (reducedProjection R M y)))
    (fun _ _ _ ↦ by simp only [map_add, add_smul, smul_add, LinearMap.add_apply]; abel)
    (fun c _ y ↦ by
      simp only [map_smul, smul_eq_mul, mul_smul, LinearMap.smul_apply, smul_add]
      rw [smul_comm (counit R M y) c])
    (fun _ _ _ ↦ by simp only [map_add, add_smul, smul_add]; abel)
    (fun c x _ ↦ by
      simp only [map_smul, smul_eq_mul, mul_smul, smul_add]
      rw [smul_comm (counit R M x) c])

variable {R M}

/-- Definitional expansion of `TensorWords.shuffleMul R M x y`. -/
theorem shuffleMul_def (x y : TensorWords R M) :
    shuffleMul R M x y =
      counit R M x • y + counit R M y • reducedInclusion R M (reducedProjection R M x) +
        reducedInclusion R M
          ((ReducedTensorWords.freeZinbielAlgebra R M).totalMul
            (reducedProjection R M x) (reducedProjection R M y)) := rfl

/-- The empty word `1` is a left identity for `TensorWords.shuffleMul R M`. -/
@[simp, grind =]
theorem one_shuffleMul (w : TensorWords R M) : shuffleMul R M 1 w = w := by simp [shuffleMul_def]

/-- Left shuffle multiplication by `algebraMap R (TensorWords R M) r` acts as scalar
multiplication by `r`. -/
@[simp, grind =]
theorem algebraMap_shuffleMul (r : R) (w : TensorWords R M) :
    shuffleMul R M (algebraMap R (TensorWords R M) r) w = r • w := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, one_shuffleMul]

/-- The empty word `1` is a right identity for `TensorWords.shuffleMul R M`. -/
@[simp, grind =]
theorem shuffleMul_one (w : TensorWords R M) : shuffleMul R M w 1 = w := by
  rw [shuffleMul_def]
  simp only [counit_one, one_smul, reducedProjection_one, map_zero, add_zero]
  rw [add_comm, ← Algebra.algebraMap_eq_smul_one,
    reducedInclusion_reducedProjection_add_algebraMap_counit]

/-- Right shuffle multiplication by `algebraMap R (TensorWords R M) r` acts as scalar
multiplication by `r`. -/
@[simp, grind =]
theorem shuffleMul_algebraMap (w : TensorWords R M) (r : R) :
    shuffleMul R M w (algebraMap R (TensorWords R M) r) = r • w := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, shuffleMul_one]

/-- On reduced tensor words embedded via `reducedInclusion R M`, `shuffleMul R M` coincides with
the symmetrized half-shuffle `halfShuffle R M x y + halfShuffle R M y x`. -/
@[simp, grind =]
theorem shuffleMul_reducedInclusion (x y : ReducedTensorWords R M) :
    shuffleMul R M (reducedInclusion R M x) (reducedInclusion R M y) =
      reducedInclusion R M
        (ReducedTensorWords.halfShuffle R M x y + ReducedTensorWords.halfShuffle R M y x) := by
  simp [shuffleMul_def]

/-- Commutativity of `TensorWords.shuffleMul`. -/
theorem shuffleMul_comm (x y : TensorWords R M) :
    shuffleMul R M x y = shuffleMul R M y x := by
  conv_lhs =>
    rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R M x,
      ← reducedInclusion_reducedProjection_add_algebraMap_counit R M y]
  conv_rhs =>
    rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R M x,
      ← reducedInclusion_reducedProjection_add_algebraMap_counit R M y]
  simp only [map_add, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
    map_smul, LinearMap.smul_apply, one_shuffleMul, shuffleMul_one,
    shuffleMul_reducedInclusion, smul_add, smul_smul]
  rw [mul_comm (counit R M y) (counit R M x)]
  abel

/-- Recursive half-shuffle law for prepending onto a possibly empty word `u : TensorWords R M`:
`(a · u) ≺ v = a · (u ⊔ j₊(v))`. -/
@[simp, grind =]
theorem halfShuffle_prepend_tensorWords (a : M) (u : TensorWords R M)
    (v : ReducedTensorWords R M) :
    ReducedTensorWords.halfShuffle R M (prepend R M a u) v =
      prepend R M a (shuffleMul R M u (reducedInclusion R M v)) := by
  conv_lhs => rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R M u]
  conv_rhs => rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R M u]
  simp only [map_add, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.smul_apply, one_shuffleMul, prepend_one,
    ReducedTensorWords.halfShuffle_ofLetter_left, prepend_reducedInclusion,
    ReducedTensorWords.halfShuffle_prepend_left, shuffleMul_reducedInclusion]

/-- Recursive expansion of `shuffleMul` on two prepended tensor words:
`j₊(a · u) ⊔ j₊(b · v) = j₊(a · (u ⊔ j₊(b · v))) + j₊(b · (j₊(a · u) ⊔ v))`. -/
theorem shuffleMul_reducedInclusion_prepend (a b : M) (u v : TensorWords R M) :
    shuffleMul R M (reducedInclusion R M (prepend R M a u))
        (reducedInclusion R M (prepend R M b v)) =
      reducedInclusion R M
        (prepend R M a (shuffleMul R M u (reducedInclusion R M (prepend R M b v)))) +
      reducedInclusion R M
        (prepend R M b (shuffleMul R M (reducedInclusion R M (prepend R M a u)) v)) := by
  rw [shuffleMul_reducedInclusion, halfShuffle_prepend_tensorWords,
    halfShuffle_prepend_tensorWords, map_add,
    shuffleMul_comm v (reducedInclusion R M (prepend R M a u))]

/-- Associativity of `TensorWords.shuffleMul`. -/
theorem shuffleMul_assoc (x y z : TensorWords R M) :
    shuffleMul R M (shuffleMul R M x y) z = shuffleMul R M x (shuffleMul R M y z) := by
  have hdec (w : TensorWords R M) :
      w = reducedInclusion R M (reducedProjection R M w) + counit R M w • 1 := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (reducedInclusion_reducedProjection_add_algebraMap_counit R M w).symm
  let Z := ReducedTensorWords.freeZinbielAlgebra R M
  have hred (u v : ReducedTensorWords R M) :
      shuffleMul R M (reducedInclusion R M u) (reducedInclusion R M v) =
        reducedInclusion R M (Z.totalMul u v) := shuffleMul_reducedInclusion u v
  conv_lhs => rw [hdec x, hdec y, hdec z]
  conv_rhs => rw [hdec x, hdec y, hdec z]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    one_shuffleMul, shuffleMul_one, hred, Z.totalMul_assoc, smul_add, smul_smul,
    mul_left_comm, mul_comm]

/-- The counit is multiplicative with respect to `TensorWords.shuffleMul`. -/
@[simp, grind =]
theorem counit_shuffleMul (x y : TensorWords R M) :
    counit R M (shuffleMul R M x y) = counit R M x * counit R M y := by
  rw [shuffleMul_def, map_add, map_add, map_smul, map_smul,
    counit_reducedInclusion, counit_reducedInclusion, smul_zero, add_zero, add_zero, smul_eq_mul]

/-- Letterwise functoriality of `TensorWords.shuffleMul`: `TensorWords.map f` intertwines
`shuffleMul` for any $R$-linear map `f : M →ₗ[R] N`. -/
theorem map_shuffleMul {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (x y : TensorWords R M) :
    map f (shuffleMul R M x y) = shuffleMul R N (map f x) (map f y) := by
  conv_lhs =>
    rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R M x,
      ← reducedInclusion_reducedProjection_add_algebraMap_counit R M y]
  conv_rhs =>
    rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R M x,
      ← reducedInclusion_reducedProjection_add_algebraMap_counit R M y]
  have hmap_inc (w : ReducedTensorWords R M) :
      map f (reducedInclusion R M w) =
        reducedInclusion R N (ReducedTensorWords.map (R := R) f w) :=
    LinearMap.congr_fun (map_comp_reducedInclusion f) w
  have hmap_alg (r : R) :
      map f (algebraMap R (TensorWords R M) r) = algebraMap R (TensorWords R N) r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Algebra.algebraMap_eq_smul_one]
  simp only [map_add, LinearMap.add_apply, hmap_inc, hmap_alg,
    algebraMap_shuffleMul, shuffleMul_algebraMap, map_smul,
    shuffleMul_reducedInclusion, ReducedTensorWords.map_halfShuffle]

end ShuffleSemiring

section SeparationWitness

/-- On $M = \mathbb{Z}^2$ (`Fin 2 → ℤ`) with standard basis vectors $e_0 = ![1, 0]$ and
$e_1 = ![0, 1]$, the shuffle product of the single-letter inclusions $\iota_M(e_0)$ and
$\iota_M(e_1)$ is strictly distinct from their concatenation product ($e_0 \otimes e_1 +
e_1 \otimes e_0 \neq e_0 \otimes e_1$). -/
theorem shuffleMul_ofLetter_fin_two_ne_mul :
    let e₀ : Fin 2 → ℤ := ![1, 0]
    let e₁ : Fin 2 → ℤ := ![0, 1]
    let ι₀ : TensorWords ℤ (Fin 2 → ℤ) :=
      reducedInclusion ℤ (Fin 2 → ℤ) (ReducedTensorWords.ofLetter ℤ (Fin 2 → ℤ) e₀)
    let ι₁ : TensorWords ℤ (Fin 2 → ℤ) :=
      reducedInclusion ℤ (Fin 2 → ℤ) (ReducedTensorWords.ofLetter ℤ (Fin 2 → ℤ) e₁)
    shuffleMul ℤ (Fin 2 → ℤ) ι₀ ι₁ ≠ ι₀ * ι₁ := by
  dsimp only
  let M := Fin 2 → ℤ
  let e₀ : M := ![1, 0]
  let e₁ : M := ![0, 1]
  intro h
  let p₁ : M →ₗ[ℤ] ℤ := LinearMap.proj 1
  let p₀ : M →ₗ[ℤ] ℤ := LinearMap.proj 0
  let φ : (Fin 2 → M) →ₘₗ[ℤ] ℤ :=
    (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap ![p₁, p₀]
  let ψ : TensorWords ℤ M →ₗ[ℤ] ℤ := PiTensorProduct.lift φ ∘ₗ component ℤ M 2
  have hshuf :
      shuffleMul ℤ M
        (reducedInclusion ℤ M (ReducedTensorWords.ofLetter ℤ M e₀))
        (reducedInclusion ℤ M (ReducedTensorWords.ofLetter ℤ M e₁)) =
      of ℤ M 2 (PiTensorProduct.tprod ℤ ![e₀, e₁] + PiTensorProduct.tprod ℤ ![e₁, e₀]) := by
    rw [shuffleMul_reducedInclusion, ReducedTensorWords.halfShuffle_ofLetter_ofLetter,
      ReducedTensorWords.halfShuffle_ofLetter_ofLetter, ReducedTensorWords.prepend_ofLetter,
      ReducedTensorWords.prepend_ofLetter, ← map_add]
    exact reducedInclusion_of ℤ M ⟨2, by omega⟩ _
  have hconcat :
      reducedInclusion ℤ M (ReducedTensorWords.ofLetter ℤ M e₀) *
        reducedInclusion ℤ M (ReducedTensorWords.ofLetter ℤ M e₁) =
      of ℤ M 2 (PiTensorProduct.tprod ℤ ![e₀, e₁]) := by
    rw [ReducedTensorWords.ofLetter_eq_of_tprod, ReducedTensorWords.ofLetter_eq_of_tprod,
      reducedInclusion_of, reducedInclusion_of]
    change of ℤ M 1 _ * of ℤ M 1 _ = of ℤ M (1 + 1) _
    rw [of_tprod_mul_of_tprod]
    refine of_tprod_congr ℤ M fun i ↦ ?_
    fin_cases i
    · exact Fin.append_left (fun _ : Fin 1 ↦ e₀) (fun _ : Fin 1 ↦ e₁) 0
    · exact Fin.append_right (fun _ : Fin 1 ↦ e₀) (fun _ : Fin 1 ↦ e₁) 0
  have hψ := congrArg ψ h
  rw [hshuf, hconcat] at hψ
  simp only [ψ, LinearMap.comp_apply, component_of, map_add, PiTensorProduct.lift.tprod] at hψ
  have h01 : φ ![e₀, e₁] = 0 := by
    simp only [φ, p₁, p₀, e₀, e₁, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; decide
  have h10 : φ ![e₁, e₀] = 1 := by
    simp only [φ, p₁, p₀, e₀, e₁, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; decide
  omega

end SeparationWitness

/-! ### 3. Word reversal and signed word-reversal antipode on `TensorWords` -/

section ReversalSemiring

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Unsigned word-reversal $R$-linear involution $\mathrm{rev}^c = \bigoplus_{n=0}^\infty \rho_n$
on `TensorWords R M`, reversing each length-$n$ tensor power via `Fin.revPerm`. -/
@[expose]
noncomputable def reverse : TensorWords R M ≃ₗ[R] TensorWords R M :=
  let revL : TensorWords R M →ₗ[R] TensorWords R M := DirectSum.lmap fun n ↦
    (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm).toLinearMap
  have hinv : revL ∘ₗ revL = LinearMap.id := linearMap_ext R M fun _ _ ↦ by
    simp only [revL, LinearMap.comp_apply, of_def, DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap,
      PiTensorProduct.reindex_tprod, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev,
      LinearMap.id_apply]
  LinearEquiv.ofLinearMap revL revL hinv hinv

/-- Definitional underlying linear map of `TensorWords.reverse R M` as a direct sum of
`PiTensorProduct.reindex Fin.revPerm`. -/
theorem reverse_def :
    (reverse R M).toLinearMap =
      DirectSum.lmap fun n ↦
        (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm).toLinearMap := rfl

variable {R M}

/-- `TensorWords.reverse R M` acts on a homogeneous length-`n` word `of R M n z` by reindexing
along `Fin.revPerm`. -/
@[simp, grind =]
theorem reverse_of (n : ℕ) (z : TensorPower R n M) :
    reverse R M (of R M n z) =
      of R M n (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm z) := by
  simp [reverse, of_def]

/-- `TensorWords.reverse R M` is self-inverse. -/
@[simp, grind =]
theorem reverse_symm : (reverse R M).symm = reverse R M := rfl

/-- Pointwise involution law for `TensorWords.reverse R M`. -/
@[simp, grind =]
theorem reverse_reverse (w : TensorWords R M) : reverse R M (reverse R M w) = w :=
  (reverse R M).symm_apply_apply w

/-- `TensorWords.reverse R M` fixes the empty word `1`. -/
@[simp, grind =]
theorem reverse_one : reverse R M (1 : TensorWords R M) = 1 := by
  rw [one_eq_of_zero, reverse_of, PiTensorProduct.reindex_tprod]
  exact of_tprod_congr R M fun i ↦ i.elim0

end ReversalSemiring

section AntipodeRing

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Signed word-reversal antipode $S^c = \bigoplus_{n=0}^\infty (-1)^n \rho_n$ on
`TensorWords R M`, acting on `of R M n z` as `(-1 : R) ^ n • of R M n (reindex Fin.revPerm z)`. -/
@[expose]
noncomputable def antipode : TensorWords R M →ₗ[R] TensorWords R M :=
  DirectSum.toModule R ℕ _ fun n ↦
    ((-1 : R) ^ n) •
      (of R M n ∘ₗ (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm).toLinearMap)

/-- Definitional construction of `TensorWords.antipode R M` via `DirectSum.toModule`. -/
theorem antipode_def :
    antipode R M =
      DirectSum.toModule R ℕ _ fun n ↦
        ((-1 : R) ^ n) •
          (of R M n ∘ₗ (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm).toLinearMap) :=
  rfl

variable {R M}

/-- `TensorWords.antipode R M` acts on a homogeneous length-`n` word `of R M n z` as
`(-1 : R) ^ n • of R M n (reindex Fin.revPerm z)`. -/
@[simp, grind =]
theorem antipode_of (n : ℕ) (z : TensorPower R n M) :
    antipode R M (of R M n z) =
      (-1 : R) ^ n • of R M n (PiTensorProduct.reindex R (fun _ : Fin n ↦ M) Fin.revPerm z) := by
  simp [antipode]

/-- `TensorWords.antipode R M` fixes the empty word `1`. -/
@[simp, grind =]
theorem antipode_one : antipode R M (1 : TensorWords R M) = 1 := by
  rw [one_eq_of_zero, antipode_of, pow_zero, one_smul, PiTensorProduct.reindex_tprod]
  exact of_tprod_congr R M fun i ↦ i.elim0

/-- `TensorWords.antipode R M` fixes every scalar `algebraMap R (TensorWords R M) r`. -/
@[simp, grind =]
theorem antipode_algebraMap (r : R) :
    antipode R M (algebraMap R (TensorWords R M) r) = algebraMap R (TensorWords R M) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

/-- The signed word-reversal antipode `TensorWords.antipode` is an involution:
`antipode ∘ₗ antipode = LinearMap.id`. -/
@[simp, grind =]
theorem antipode_comp_antipode : antipode R M ∘ₗ antipode R M = LinearMap.id := by
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, antipode_of, map_smul, antipode_of, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod, LinearMap.id_apply]
  exact of_tprod_congr R M fun i ↦ congrArg x (Fin.rev_rev i)

/-- Pointwise involution law for `TensorWords.antipode R M`. -/
@[simp, grind =]
theorem antipode_antipode (w : TensorWords R M) : antipode R M (antipode R M w) = w :=
  LinearMap.congr_fun antipode_comp_antipode w

/-- The counit is invariant under `TensorWords.antipode`: `counit ∘ₗ antipode = counit`. -/
@[simp, grind =]
theorem counit_comp_antipode : counit R M ∘ₗ antipode R M = counit R M := by
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, antipode_of, map_smul]
  rcases n with _ | n
  · have h0 (y : Fin 0 → M) : of R M 0 (PiTensorProduct.tprod R y) = 1 :=
      one_eq_of_zero R M ▸ of_tprod_congr R M fun i ↦ i.elim0
    rw [PiTensorProduct.reindex_tprod, h0, h0, pow_zero, one_smul]
  · rw [counit_of_of_ne_zero R M (Nat.succ_ne_zero n),
      counit_of_of_ne_zero R M (Nat.succ_ne_zero n), smul_zero]

/-- Pointwise counit invariance under `TensorWords.antipode R M`. -/
@[simp, grind =]
theorem counit_antipode (w : TensorWords R M) : counit R M (antipode R M w) = counit R M w :=
  LinearMap.congr_fun counit_comp_antipode w

/-- Letterwise functoriality of `TensorWords.antipode`: `map f ∘ₗ antipode = antipode ∘ₗ map f`. -/
theorem map_comp_antipode {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    map f ∘ₗ antipode R M = antipode R N ∘ₗ map f :=
  linearMap_ext R M fun _ _ ↦ by
    simp only [LinearMap.comp_apply, antipode_of, map_smul, map_of,
      PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]

/-- Pointwise naturality of `TensorWords.antipode` under `TensorWords.map f`. -/
@[simp, grind =]
theorem map_antipode {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (w : TensorWords R M) :
    map f (antipode R M w) = antipode R N (map f w) :=
  LinearMap.congr_fun (map_comp_antipode f) w

private lemma antipode_subword {N : ℕ} (x : Fin N → M) {a b : ℕ} (hab : a + b ≤ N) :
    antipode R M (subword R x a b) =
      (-1 : R) ^ b • of R M b
        (PiTensorProduct.tprod R fun j : Fin b ↦
          x ⟨a + (b - 1 - j.val), by have := j.isLt; omega⟩) := by
  rw [subword_eq_of_tprod R x hab, antipode_of, PiTensorProduct.reindex_tprod]
  congr 1
  refine of_tprod_congr R M fun j ↦ congrArg x (Fin.ext ?_)
  simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega

/-- Recursive prepended form of `TensorWords.antipode` on a nonempty `subword`. -/
theorem antipode_subword_pos_eq_prepend {N : ℕ} (x : Fin N → M) {a k : ℕ}
    (hk : 0 < k) (hak : a + k ≤ N) :
    antipode R M (subword R x a k) =
      -reducedInclusion R M
        (prepend R M (x ⟨a + k - 1, by omega⟩) (antipode R M (subword R x a (k - 1)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp only [Nat.add_sub_cancel]
  rw [antipode_subword x hak, antipode_subword x (by omega : a + m ≤ N),
    map_smul, map_smul, prepend_of_tprod, reducedInclusion_of R M ⟨m + 1, by omega⟩,
    pow_succ', neg_one_mul]
  have hneg := neg_smul ((-1 : R) ^ m) (of R M (m + 1)
    (PiTensorProduct.tprod R fun j : Fin (m + 1) ↦
      x ⟨a + (m + 1 - 1 - j.val), by have := j.isLt; omega⟩))
  rw [hneg, neg_inj]
  congr 1
  refine of_tprod_congr R M fun j ↦ ?_
  induction j using Fin.cases with
  | zero =>
    simp only [Fin.val_zero, Nat.sub_zero, Fin.cons_zero]
    exact congrArg x (Fin.ext (by dsimp only; omega))
  | succ i =>
    simp only [Fin.val_succ, Fin.cons_succ]
    exact congrArg x (Fin.ext (by simp; omega))

/-- Coalgebra anti-endomorphism property of `TensorWords.antipode`:
`deconcatenation ∘ₗ antipode = comm ∘ₗ (antipode ⊗ antipode) ∘ₗ deconcatenation`. -/
theorem deconcatenation_comp_antipode :
    deconcatenation R M ∘ₗ antipode R M =
      (TensorProduct.comm R (TensorWords R M) (TensorWords R M)).toLinearMap ∘ₗ
        TensorProduct.map (antipode R M) (antipode R M) ∘ₗ deconcatenation R M := by
  refine linearMap_ext R M fun n x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let revTuple : Fin n → M := fun j ↦ x ⟨n - 1 - j.val, by have := j.isLt; omega⟩
  have hrev : antipode R M (subword R x 0 n) =
      (-1 : R) ^ n • of R M n (PiTensorProduct.tprod R revTuple) := by
    simpa only [revTuple, Nat.zero_add] using antipode_subword (R := R) x (a := 0) (b := n)
      (by omega)
  rw [of_tprod_eq_subword R x, deconcatenation_subword R x, map_sum, map_sum,
    hrev, map_smul, of_tprod_eq_subword R revTuple, deconcatenation_subword R revTuple,
    Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  have hsub : n + 1 - 1 - c = n - c := by omega
  rw [hsub]
  simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul, Nat.zero_add]
  have hsub2 : subword R revTuple (n - c) (n - (n - c)) = subword R revTuple (n - c) c :=
    congrArg (subword R revTuple (n - c)) (by omega)
  rw [hsub2, subword_eq_of_tprod R revTuple (a := 0) (b := n - c) (by omega),
    subword_eq_of_tprod R revTuple (a := n - c) (b := c) (by omega),
    antipode_subword x (a := c) (b := n - c) (by omega),
    antipode_subword x (a := 0) (b := c) (by omega),
    TensorProduct.smul_tmul_smul, ← pow_add]
  have hpow : (-1 : R) ^ n = (-1 : R) ^ (n - c + c) := congrArg ((-1 : R) ^ ·) (by omega)
  refine congrArg₂ (· • ·) hpow ?_
  congr 1
  · refine of_tprod_congr R M fun j ↦ congrArg x (Fin.ext ?_); dsimp only [revTuple]; omega
  · refine of_tprod_congr R M fun j ↦ congrArg x (Fin.ext ?_); dsimp only [revTuple]; omega

end AntipodeRing

end TensorWords

end TauCeti

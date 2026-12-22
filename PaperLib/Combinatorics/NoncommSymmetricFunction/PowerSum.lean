module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Ribbon
public import PaperLib.Combinatorics.SymmetricFunction.PowerSum

/-!
# Power-Sum Generators of the First Kind ($\Psi_\alpha$) and Forgetful Map to `SymmetricFunction`

This module develops the forgetful algebra homomorphism from `NSym R` to
`TauCeti.SymmetricFunction R` and the noncommutative power-sum generators of the first kind:

1. **Partition of a composition and forgetful morphism (`NSym.partitionOfComp`,
   `NSym.forgetToSym`)**:
   Defining $\chi : \mathrm{NSym}(R) \to \Lambda_R$ sending $H_n \mapsto h_n$ and
   $H_\alpha \mapsto h_{\mathrm{sort}(\alpha)}$, compatibility `NSym.specialization_forgetToSym`
   with `NSym.forgetToMvPoly`, surjectivity over commutative rings, and non-injectivity witnesses.
2. **Power-sum generators of the first kind (`NSym.hookComp`, `NSym.PsiGen`, `NSym.PsiBasis`)**:
   Defining $\Psi_n := \sum_{i = 0}^{n - 1} (-1)^i R_{(1^i, n - i)}$ and
   $\Psi_\alpha := \Psi_{\alpha_1} \cdots \Psi_{\alpha_r}$, proving the universal commutative-ring
   telescoping Newton identity $n H_n = \sum_{i = 0}^{n - 1} H_i \Psi_{n - i}$
   (`NSym.natCast_mul_HBasis_singleton_eq_sum`), and deducing $\chi(\Psi_n) = p_n$ and
   $\chi(\Psi_\alpha) = p_{\mathrm{sort}(\alpha)}$ over any commutative ring $R$.

## Main declarations

- `NSym.partitionOfComp`, `NSym.forgetToSym`, `NSym.forgetToSym_HBasis`,
  `NSym.specialization_forgetToSym`, `NSym.not_injective_forgetToSym`,
  `NSym.forgetToSym_surjective`
- `NSym.hookComp`, `NSym.PsiGen`, `NSym.PsiBasis`, `NSym.map_PsiGen`, `NSym.map_PsiBasis`
- `NSym.natCast_mul_HBasis_singleton_eq_sum`, `NSym.PsiGen_eq_natCast_mul_HBasis_sub`,
  `NSym.forgetToSym_PsiGen`, `NSym.forgetToSym_PsiBasis`,
  `NSym.forgetToMvPoly_PsiGen`, `NSym.forgetToMvPoly_PsiBasis`

## References

* John M. Campbell, *A lift of chromatic symmetric functions to $\textsf{NSym}$*,
  arXiv:2410.04669 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NSym

open Finset TauCeti

/-! ### Partitions from Compositions and Forgetful Map to `SymmetricFunction` -/

section ForgetToSym

/-- The integer partition $\mathrm{sort}(\alpha) \vdash |\alpha|$ obtained by forgetting the order
of parts in a strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
def partitionOfComp (α : List ℕ+) : (compWeight α).Partition where
  parts := Multiset.ofList (α.map PNat.val)
  parts_pos {p} hp := by
    rw [Multiset.mem_coe, List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp
    exact a.pos
  parts_sum := by simp [compWeight_def]

@[simp, grind =] theorem partitionOfComp_parts (α : List ℕ+) :
    (partitionOfComp α).parts = Multiset.ofList (α.map PNat.val) := (rfl)

@[simp, grind =] theorem partitionOfComp_nil :
    partitionOfComp [] = Nat.Partition.indiscrete 0 := by
  exact Nat.Partition.ext rfl

@[simp, grind =] theorem partitionOfComp_singleton (a : ℕ+) :
    partitionOfComp [a] = Nat.Partition.indiscrete (a : ℕ) := by
  exact Nat.Partition.ext (by simp)

/-- A composition $\alpha$ sorts to the indiscrete partition $(n)$ ($n \in \mathbb{N}_+$) if and
only if $\alpha = [n]$. -/
theorem partitionOfComp_parts_eq_singleton_iff {n : ℕ+} {α : List ℕ+} :
    (partitionOfComp α).parts = {(n : ℕ)} ↔ α = [n] := by
  constructor
  · intro h
    have hcard : α.length = 1 := by
      have hc := congrArg Multiset.card h
      simpa using hc
    rcases List.length_eq_one_iff.mp hcard with ⟨a, rfl⟩
    simp only [partitionOfComp_parts, List.map_singleton, Multiset.coe_singleton,
      Multiset.singleton_inj] at h
    simp [PNat.eq h]
  · rintro rfl
    simp

variable (R : Type*) [CommSemiring R]

/-- The forgetful $R$-algebra homomorphism $\chi : \mathrm{NSym}(R) \to \Lambda_R$ sending
$H_n \mapsto h_n$ and $H_\alpha \mapsto h_{\mathrm{sort}(\alpha)}$. -/
noncomputable def forgetToSym : NSym R →ₐ[R] SymmetricFunction R :=
  lift fun a : ℕ+ ↦ DirectSum.of _ (a : ℕ) (stableHsymm R a)

/-- Definitional expansion of `NSym.forgetToSym`. -/
theorem forgetToSym_def :
    forgetToSym R = lift fun a : ℕ+ ↦ DirectSum.of _ (a : ℕ) (stableHsymm R a) := (rfl)

variable {R}

theorem forgetToSym_HBasis_singleton (a : ℕ+) :
    forgetToSym R (HBasis [a] : NSym R) = DirectSum.of _ (a : ℕ) (stableHsymm R a) := by
  rw [forgetToSym_def, lift_HBasis, List.map_singleton, List.prod_singleton]

theorem forgetToSym_HGen_pnat (a : ℕ+) :
    forgetToSym R (HGen (a.val : ℤ) : NSym R) = DirectSum.of _ (a : ℕ) (stableHsymm R a) := by
  rw [HGen_pnat, forgetToSym_HBasis_singleton]

/-- On a basis element $H_\alpha$, $\chi(H_\alpha) = h_{\mathrm{sort}(\alpha)}$. -/
@[simp, grind =] theorem forgetToSym_HBasis (α : List ℕ+) :
    forgetToSym R (HBasis α : NSym R) =
      DirectSum.of _ (compWeight α) (stableHsymmPart R (partitionOfComp α)) := by
  rw [forgetToSym_def, lift_HBasis, SymmetricFunction.of_stableHsymmPart]
  simp only [partitionOfComp_parts, Multiset.map_coe, Multiset.prod_coe, List.map_map,
    Function.comp_def]

/-- Specializing `forgetToSym R f` to `d` variables recovers `forgetToMvPoly (Fin d) f`. -/
theorem specialization_forgetToSym (d : ℕ) (f : NSym R) :
    SymmetricFunction.specialization R d (forgetToSym R f) = forgetToMvPoly (Fin d) f := by
  have hcomp : (SymmetricFunction.specialization R d).comp (forgetToSym R) =
      forgetToMvPoly (R := R) (Fin d) := by
    refine algHom_ext fun a ↦ ?_
    rw [AlgHom.comp_apply, forgetToSym_HBasis_singleton, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableHsymm, forgetToMvPoly_HBasis, List.map_singleton,
      List.prod_singleton]
  exact DFunLike.congr_fun hcomp f

/-- Over any nontrivial commutative semiring $R$, `NSym.forgetToSym R` is not injective. -/
theorem not_injective_forgetToSym [Nontrivial R] :
    ¬ Function.Injective (forgetToSym (R := R)) := by
  intro hinj
  have heq : forgetToSym R (HBasis [(1 : ℕ+), 2] : NSym R) =
      forgetToSym R (HBasis [(2 : ℕ+), 1] : NSym R) := by
    rw [HBasis_cons 1 [2], HBasis_cons 2 [1], map_mul, map_mul, mul_comm]
  exact HBasis_one_two_ne_two_one (hinj heq)

end ForgetToSym

section ForgetToSymRing

/-- Over any commutative ring $R$, `NSym.forgetToSym R` is surjective onto $\Lambda_R$. -/
theorem forgetToSym_surjective {R : Type*} [CommRing R] :
    Function.Surjective (forgetToSym (R := R)) := by
  intro y
  obtain ⟨p, rfl⟩ := (SymmetricFunction.hsymmAlgEquiv R).surjective y
  have hmem : SymmetricFunction.hsymmAlgEquiv R p ∈ (forgetToSym (R := R)).range := by
    rw [SymmetricFunction.hsymmAlgEquiv_apply]
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [SymmetricFunction.hsymmAlgHom_def, MvPolynomial.aeval_C]
      exact ⟨algebraMap R (NSym R) r, AlgHom.commutes _ r⟩
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ ih₁ ih₂
    | mul_X p₁ r ih =>
      rw [map_mul, SymmetricFunction.hsymmAlgHom_X]
      exact Subalgebra.mul_mem _ ih
        ⟨HBasis [(⟨r + 1, Nat.succ_pos r⟩ : ℕ+)],
          forgetToSym_HBasis_singleton (⟨r + 1, Nat.succ_pos r⟩ : ℕ+)⟩
  exact hmem

end ForgetToSymRing

/-! ### Power-Sum Generators of the First Kind $\Psi_n$ and Telescoping Identity -/

section PsiGenerators

/-- The hook composition $(1^i, n - i) \vDash n$ for $n \in \mathbb{N}_+$ and $i < n$. -/
def hookComp (n : ℕ+) (i : Fin (n : ℕ)) : List ℕ+ :=
  List.replicate i.val (1 : ℕ+) ++ [Nat.toPNat ((n : ℕ) - i.val) (Nat.sub_pos_of_lt i.isLt)]

/-- Definitional expansion of `NSym.hookComp`. -/
theorem hookComp_def (n : ℕ+) (i : Fin (n : ℕ)) :
    hookComp n i =
      List.replicate i.val (1 : ℕ+) ++
        [Nat.toPNat ((n : ℕ) - i.val) (Nat.sub_pos_of_lt i.isLt)] := (rfl)

@[simp, grind =] theorem hookComp_zero (n : ℕ+) :
    hookComp n 0 = [n] := by
  rw [hookComp_def]
  change List.replicate 0 (1 : ℕ+) ++
      [Nat.toPNat ((n : ℕ) - 0) (Nat.sub_pos_of_lt (0 : Fin n).isLt)] = [n]
  rw [List.replicate_zero, List.nil_append]
  exact congrArg (· :: []) (PNat.eq (by simp [Nat.toPNat]))

@[simp, grind =] theorem length_hookComp (n : ℕ+) (i : Fin (n : ℕ)) :
    (hookComp n i).length = i.val + 1 := by
  rw [hookComp_def, List.length_append, List.length_replicate, List.length_singleton]

@[simp, grind =] theorem compWeight_hookComp (n : ℕ+) (i : Fin (n : ℕ)) :
    compWeight (hookComp n i) = n := by
  have hi : i.val < (n : ℕ) := i.isLt
  rw [hookComp_def, compWeight_append, compWeight_singleton, Nat.toPNat, PNat.mk_coe,
    compWeight_def, List.map_replicate, PNat.one_coe, List.sum_replicate, smul_eq_mul, mul_one]
  omega

theorem hookComp_ne_nil (n : ℕ+) (i : Fin (n : ℕ)) : hookComp n i ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [length_hookComp] at hl
  exact Nat.succ_ne_zero _ hl

private lemma hookComp_succ {n : ℕ+} {k : ℕ} (hk : k + 1 < (n : ℕ)) :
    hookComp n ⟨k + 1, hk⟩ =
      (1 : ℕ+) :: hookComp (Nat.toPNat ((n : ℕ) - 1) (by omega)) ⟨k, by
        rw [Nat.toPNat, PNat.mk_coe]; omega⟩ := by
  rw [hookComp_def, hookComp_def, List.replicate_succ, List.cons_append]
  congr 2
  exact congrArg (· :: []) (PNat.eq (by simp only [Nat.toPNat, PNat.mk_coe]; omega))

private lemma nearConcat_singleton_hookComp_zero (a b : ℕ+) :
    nearConcat [a] (hookComp b ⟨0, b.pos⟩) = [a + b] := by
  change nearConcat [a] (hookComp b 0) = [a + b]
  rw [hookComp_zero, nearConcat_singleton_cons]

private lemma nearConcat_singleton_hookComp_succ (a b : ℕ+) {k : ℕ} (hk : k + 1 < (b : ℕ)) :
    nearConcat [a] (hookComp b ⟨k + 1, hk⟩) =
      (a + 1) :: hookComp (Nat.toPNat ((b : ℕ) - 1) (by omega)) ⟨k, by
        rw [Nat.toPNat, PNat.mk_coe]; omega⟩ := by
  rw [hookComp_succ hk, nearConcat_singleton_cons]

variable {R : Type*} [CommRing R]

/-- The power-sum generator of the first kind
$\Psi_n := \sum_{i = 0}^{n - 1} (-1)^i R_{(1^i, n - i)}$ in `NSym R` ($n \in \mathbb{N}_+$). -/
noncomputable def PsiGen (n : ℕ+) : NSym R :=
  ∑ i : Fin (n : ℕ), ((-1 : R) ^ (i : ℕ)) • RBasis (hookComp n i)

/-- Definitional expansion of `NSym.PsiGen`. -/
theorem PsiGen_def (n : ℕ+) :
    (PsiGen n : NSym R) =
      ∑ i : Fin (n : ℕ), ((-1 : R) ^ (i : ℕ)) • RBasis (hookComp n i) := (rfl)

@[simp, grind =] theorem PsiGen_one : (PsiGen (1 : ℕ+) : NSym R) = HBasis [(1 : ℕ+)] := by
  rw [PsiGen_def]
  change (∑ i : Fin 1, ((-1 : R) ^ (i : ℕ)) • RBasis (hookComp (1 : ℕ+) i)) = _
  rw [Fin.sum_univ_one]
  change ((-1 : R) ^ (0 : ℕ)) • RBasis (hookComp (1 : ℕ+) 0) = _
  rw [pow_zero, one_smul, hookComp_zero, RBasis_singleton]

/-- The power-sum basis element $\Psi_\alpha := \Psi_{\alpha_1} \cdots \Psi_{\alpha_r}$ indexed by
a strong composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
noncomputable def PsiBasis (α : List ℕ+) : NSym R := (α.map (PsiGen (R := R))).prod

/-- Definitional expansion of `NSym.PsiBasis`. -/
theorem PsiBasis_def (α : List ℕ+) :
    (PsiBasis α : NSym R) = (α.map (PsiGen (R := R))).prod := (rfl)

@[simp, grind =] theorem PsiBasis_nil : (PsiBasis ([] : List ℕ+) : NSym R) = 1 := (rfl)

@[simp, grind =] theorem PsiBasis_singleton (a : ℕ+) :
    (PsiBasis [a] : NSym R) = PsiGen a := by
  simp [PsiBasis_def]

@[simp, grind =] theorem PsiBasis_mul (α β : List ℕ+) :
    (PsiBasis α : NSym R) * PsiBasis β = PsiBasis (α ++ β) := by
  simp [PsiBasis_def]

theorem PsiBasis_cons (a : ℕ+) (α : List ℕ+) :
    (PsiBasis (a :: α) : NSym R) = PsiGen a * PsiBasis α := (rfl)

@[simp, grind =] theorem map_PsiGen {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ+) :
    map φ (PsiGen n) = PsiGen n := by
  have hscalar : ∀ r : R, map φ (algebraMap R (NSym R) r) = algebraMap S (NSym S) (φ r) :=
    fun r ↦ by simp [map_def, MonoidAlgebra.coe_algebraMap]
  have hRBasis : ∀ β : List ℕ+, map φ (RBasis β : NSym R) = RBasis β := fun β ↦ by
    rw [RBasis_def, RBasis_def, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hscalar, map_HBasis, map_pow, map_neg,
      map_one]
  rw [PsiGen_def, PsiGen_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hscalar, hRBasis, map_pow, map_neg, map_one]

@[simp, grind =] theorem map_PsiBasis {S : Type*} [CommRing S] (φ : R →+* S) (α : List ℕ+) :
    map φ (PsiBasis α) = PsiBasis α := by
  rw [PsiBasis_def, PsiBasis_def, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ ↦ map_PsiGen φ a)

private noncomputable def newtonTailSum (n : ℕ+) (i : ℕ) : NSym R :=
  if hi : 0 < i ∧ i < (n : ℕ) then
    ∑ j : Fin ((n : ℕ) - i), ((-1 : R) ^ j.val) •
      RBasis (Nat.toPNat i hi.1 ::
        hookComp (Nat.toPNat ((n : ℕ) - i) (Nat.sub_pos_of_lt hi.2))
          ⟨j.val, by rw [Nat.toPNat, PNat.mk_coe]; exact j.isLt⟩)
  else 0

private lemma newtonTailSum_zero (n : ℕ+) : (newtonTailSum (R := R) n 0 : NSym R) = 0 := by
  simp [newtonTailSum]

private lemma newtonTailSum_self (n : ℕ+) : (newtonTailSum (R := R) n n : NSym R) = 0 := by
  simp [newtonTailSum]

private lemma sum_fin_succ_nat {M : Type*} [AddCommMonoid M] :
    ∀ (m : ℕ) (hm : 0 < m) (f : Fin m → M),
      (∑ i : Fin m, f i) = f ⟨0, hm⟩ + ∑ j : Fin (m - 1), f ⟨j.val + 1, by omega⟩
  | 0, hm, _ => absurd rfl hm.ne'
  | _ + 1, _, f => Fin.sum_univ_succ f

private lemma sum_fin_succ_pnat {M : Type*} [AddCommMonoid M] (n : ℕ+)
    (f : Fin (n : ℕ) → M) :
    (∑ i : Fin (n : ℕ), f i) =
      f ⟨0, n.pos⟩ + ∑ j : Fin ((n : ℕ) - 1), f ⟨j.val + 1, by omega⟩ :=
  sum_fin_succ_nat (n : ℕ) n.pos f

private lemma one_mul_PsiGen_eq (n : ℕ+) :
    (1 : NSym R) * PsiGen n =
      RBasis [n] + newtonTailSum n 0 - newtonTailSum n 1 := by
  rw [one_mul, newtonTailSum_zero, add_zero, PsiGen_def, sum_fin_succ_pnat n]
  dsimp only
  rw [pow_zero, one_smul]
  change RBasis (hookComp n 0) + _ = _
  rw [hookComp_zero]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt n.pos) with hn1 | hn1
  · have hn_eq : (n : ℕ) = 1 := hn1.symm
    have htail1 : (newtonTailSum (R := R) n 1 : NSym R) = 0 := by
      simp [newtonTailSum, hn_eq]
    rw [htail1, sub_zero]
    have hzero : (∑ j : Fin ((n : ℕ) - 1), ((-1 : R) ^ (j.val + 1)) •
        (RBasis (hookComp n ⟨j.val + 1, by omega⟩) : NSym R)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj := j.isLt
        omega
    rw [hzero, add_zero]
  · have hpos : (0 : ℕ) < 1 ∧ 1 < (n : ℕ) := ⟨Nat.one_pos, hn1⟩
    have htail1 : (newtonTailSum (R := R) n 1 : NSym R) =
        ∑ j : Fin ((n : ℕ) - 1), ((-1 : R) ^ j.val) •
          RBasis ((1 : ℕ+) ::
            hookComp (Nat.toPNat ((n : ℕ) - 1) (Nat.sub_pos_of_lt hn1))
              ⟨j.val, by rw [Nat.toPNat, PNat.mk_coe]; exact j.isLt⟩) := by
      rw [newtonTailSum, dite_eq_left hpos]
      rfl
    rw [htail1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, mul_neg_one, neg_smul, hookComp_succ]

private lemma HBasis_singleton_mul_PsiGen_eq (n : ℕ+) {i : ℕ} (hi0 : 0 < i) (hin : i < (n : ℕ)) :
    (HBasis [Nat.toPNat i hi0] : NSym R) *
        PsiGen (Nat.toPNat ((n : ℕ) - i) (Nat.sub_pos_of_lt hin)) =
      RBasis [n] + newtonTailSum n i - newtonTailSum n (i + 1) := by
  let a : ℕ+ := Nat.toPNat i hi0
  let b : ℕ+ := Nat.toPNat ((n : ℕ) - i) (Nat.sub_pos_of_lt hin)
  have hb_val : (b : ℕ) = (n : ℕ) - i := rfl
  change (HBasis [a] : NSym R) * PsiGen b = _
  rw [← RBasis_singleton a, PsiGen_def, Finset.mul_sum]
  have hterm : ∀ j : Fin (b : ℕ),
      (RBasis [a] : NSym R) * (((-1 : R) ^ j.val) • RBasis (hookComp b j)) =
        ((-1 : R) ^ j.val) • RBasis (a :: hookComp b j) +
          ((-1 : R) ^ j.val) • RBasis (nearConcat [a] (hookComp b j)) := fun j ↦ by
    rw [Algebra.mul_smul_comm, RBasis_mul (List.cons_ne_nil a []) (hookComp_ne_nil b j),
      smul_add, List.singleton_append]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hleft : (∑ j : Fin (b : ℕ), ((-1 : R) ^ j.val) • (RBasis (a :: hookComp b j) : NSym R)) =
      newtonTailSum n i := by
    rw [newtonTailSum, dite_eq_left ⟨hi0, hin⟩]
    rfl
  rw [hleft, sum_fin_succ_pnat b]
  dsimp only
  rw [pow_zero, one_smul, nearConcat_singleton_hookComp_zero]
  have hab : a + b = n := PNat.eq (by change i + ((n : ℕ) - i) = n; omega)
  rw [hab]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hin) with hn_eq | hn_lt
  · have htail_next : (newtonTailSum (R := R) n (i + 1) : NSym R) = 0 := by
      have hnot : ¬ (0 < i + 1 ∧ i + 1 < (n : ℕ)) := by omega
      rw [newtonTailSum, dite_eq_right hnot]
    have hzero : (∑ j : Fin ((b : ℕ) - 1), ((-1 : R) ^ (j.val + 1)) •
        (RBasis (nearConcat [a] (hookComp b ⟨j.val + 1, by omega⟩)) : NSym R)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj := j.isLt
        omega
    rw [htail_next, hzero, add_zero, sub_zero, add_comm]
  · have htail_next : (newtonTailSum (R := R) n (i + 1) : NSym R) =
        ∑ j : Fin ((b : ℕ) - 1), ((-1 : R) ^ j.val) •
          RBasis ((a + 1) ::
            hookComp (Nat.toPNat ((b : ℕ) - 1) (by omega))
              ⟨j.val, by rw [Nat.toPNat, PNat.mk_coe]; exact j.isLt⟩) := by
      rw [newtonTailSum, dite_eq_left ⟨Nat.succ_pos i, hn_lt⟩]
      have hcongr : ∀ m : ℕ, (hm : m = (b : ℕ) - 1) →
          (∑ j : Fin m, ((-1 : R) ^ j.val) •
            (RBasis (Nat.toPNat (i + 1) (Nat.succ_pos i) ::
              hookComp (Nat.toPNat m (hm ▸ by omega))
                ⟨j.val, by rw [Nat.toPNat, PNat.mk_coe]; exact j.isLt⟩) : NSym R)) =
          ∑ j : Fin ((b : ℕ) - 1), ((-1 : R) ^ j.val) •
            RBasis ((a + 1) ::
              hookComp (Nat.toPNat ((b : ℕ) - 1) (by omega))
                ⟨j.val, by rw [Nat.toPNat, PNat.mk_coe]; exact j.isLt⟩) := fun m hm ↦ by
        subst hm
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
      exact hcongr ((n : ℕ) - (i + 1)) (by omega)
    have hsum_neg : (∑ j : Fin ((b : ℕ) - 1), ((-1 : R) ^ (j.val + 1)) •
        (RBasis (nearConcat [a] (hookComp b ⟨j.val + 1, by omega⟩)) : NSym R)) =
        - newtonTailSum n (i + 1) := by
      rw [htail_next, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_neg_one, neg_smul,
        nearConcat_singleton_hookComp_succ a b (by omega)]
    rw [hsum_neg, ← sub_eq_add_neg, add_sub_assoc', add_comm (newtonTailSum n i) (RBasis [n])]

/-- **Telescoping Newton identity in `NSym R`**: over any commutative ring $R$ and for every
$n \in \mathbb{N}_+$,
$$n H_n = \sum_{i = 0}^{n - 1} H_i \Psi_{n - i}.$$ -/
theorem natCast_mul_HBasis_singleton_eq_sum (n : ℕ+) :
    ((n : ℕ) : R) • (HBasis [n] : NSym R) =
      ∑ i : Fin (n : ℕ), HGen (i.val : ℤ) *
        PsiGen (Nat.toPNat ((n : ℕ) - i.val) (Nat.sub_pos_of_lt i.isLt)) := by
  have hterm : ∀ i : Fin (n : ℕ),
      (HGen (i.val : ℤ) : NSym R) *
          PsiGen (Nat.toPNat ((n : ℕ) - i.val) (Nat.sub_pos_of_lt i.isLt)) =
        RBasis [n] + newtonTailSum n i.val - newtonTailSum n (i.val + 1) := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
    · have hn_eq : Nat.toPNat ((n : ℕ) - i.val) (Nat.sub_pos_of_lt i.isLt) = n :=
        PNat.eq (by simp [Nat.toPNat, hi0])
      rw [hn_eq, hi0, Nat.cast_zero, HGen_zero]
      exact one_mul_PsiGen_eq n
    · have hi_pnat : (HGen (i.val : ℤ) : NSym R) = HBasis [Nat.toPNat i.val hi_pos] :=
        HGen_pnat (Nat.toPNat i.val hi_pos)
      rw [hi_pnat]
      exact HBasis_singleton_mul_PsiGen_eq n hi_pos i.isLt
  simp_rw [hterm]
  have hsplit : (∑ i : Fin (n : ℕ), ((RBasis [n] : NSym R) + newtonTailSum n i.val -
      newtonTailSum n (i.val + 1))) =
      (∑ _i : Fin (n : ℕ), (RBasis [n] : NSym R)) +
        ∑ i : Fin (n : ℕ), (newtonTailSum (R := R) n i.val - newtonTailSum n (i.val + 1)) := by
    simp only [add_sub_assoc]
    exact Finset.sum_add_distrib
  have htel : (∑ i : Fin (n : ℕ), (newtonTailSum (R := R) n i.val - newtonTailSum n (i.val + 1))) =
      newtonTailSum n 0 - newtonTailSum n (n : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (newtonTailSum (R := R) n k - newtonTailSum n (k + 1)))]
    exact Finset.sum_range_sub' (fun k ↦ (newtonTailSum (R := R) n k : NSym R)) (n : ℕ)
  rw [hsplit, Finset.sum_const, Finset.card_fin, htel, newtonTailSum_zero, newtonTailSum_self,
    sub_zero, add_zero, RBasis_singleton, nsmul_eq_mul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- Isolating $\Psi_n$ from the noncommutative Newton identity ($n \in \mathbb{N}_+$):
$$\Psi_n = n H_n - \sum_{i = 0}^{n - 2} H_{i + 1} \Psi_{n - 1 - i}.$$ -/
theorem PsiGen_eq_natCast_mul_HBasis_sub (n : ℕ+) :
    (PsiGen n : NSym R) =
      ((n : ℕ) : R) • (HBasis [n] : NSym R) -
        ∑ i : Fin ((n : ℕ) - 1), HBasis [Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)] *
          PsiGen (Nat.toPNat ((n : ℕ) - (i.val + 1)) (by omega)) := by
  have h := natCast_mul_HBasis_singleton_eq_sum (R := R) n
  rw [sum_fin_succ_pnat n] at h
  dsimp only at h
  have h0 : Nat.toPNat ((n : ℕ) - 0) (Nat.sub_pos_of_lt n.pos) = n := PNat.eq rfl
  rw [Nat.cast_zero, HGen_zero, one_mul, h0] at h
  have htail : (∑ j : Fin ((n : ℕ) - 1), (HGen ((j.val + 1 : ℕ) : ℤ) : NSym R) *
        PsiGen (Nat.toPNat ((n : ℕ) - (j.val + 1)) (by omega))) =
      ∑ i : Fin ((n : ℕ) - 1), HBasis [Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)] *
        PsiGen (Nat.toPNat ((n : ℕ) - (i.val + 1)) (by omega)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgen : (HGen ((i.val + 1 : ℕ) : ℤ) : NSym R) =
        HBasis [Nat.toPNat (i.val + 1) (Nat.succ_pos i.val)] :=
      HGen_pnat (Nat.toPNat (i.val + 1) (Nat.succ_pos i.val))
    rw [hgen]
  rw [htail] at h
  exact eq_sub_of_add_eq h.symm

private lemma of_stablePsum_congr_eq {a b : ℕ} (hab : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) a (stablePsum R ha) :
        SymmetricFunction R) =
      DirectSum.of _ b (stablePsum R hb) := by
  subst hab
  rfl

private lemma of_stableHsymm_congr_eq {a b : ℕ} (hab : a = b) :
    (DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) a (stableHsymm R a) :
        SymmetricFunction R) =
      DirectSum.of _ b (stableHsymm R b) := by
  subst hab
  rfl

private lemma sum_fin_congr_eq {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a = b)
    (f : Fin a → M) (g : Fin b → M)
    (hfg : ∀ (i : ℕ) (ha : i < a) (hb : i < b), f ⟨i, ha⟩ = g ⟨i, hb⟩) :
    (∑ x : Fin a, f x) = ∑ y : Fin b, g y := by
  subst hab
  exact Finset.sum_congr rfl fun x _ ↦ hfg x.val x.isLt x.isLt

/-- Over any commutative ring $R$, the forgetful homomorphism maps $\Psi_n$ to the power sum
$p_n \in \Lambda_R$. -/
@[simp, grind =] theorem forgetToSym_PsiGen (n : ℕ+) :
    forgetToSym R (PsiGen n : NSym R) =
      DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (n : ℕ) (stablePsum R n.ne_zero) := by
  have hnat : ∀ (m : ℕ) (n' : ℕ+), (n' : ℕ) = m →
      forgetToSym R (PsiGen n' : NSym R) =
        DirectSum.of (fun m ↦ ↥(stableSymmetricSubmodule R m)) (n' : ℕ)
          (stablePsum R n'.ne_zero) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n' hn'
      cases m with
      | zero => exact absurd hn' n'.ne_zero
      | succ k =>
        rw [PsiGen_eq_natCast_mul_HBasis_sub (R := R) n', map_sub, map_smul,
          forgetToSym_HBasis_singleton, map_sum,
          of_stablePsum_congr_eq hn' n'.ne_zero (Nat.succ_ne_zero k),
          SymPowerSum.of_stablePsum_eq_natCast_mul_stableHsymm_sub (R := R) k]
        congr 1
        · rw [of_stableHsymm_congr_eq hn', hn', Algebra.smul_def, map_natCast]
        · refine sum_fin_congr_eq (by omega : (n' : ℕ) - 1 = k) _ _ fun j hj1 hj2 ↦ ?_
          dsimp only
          rw [map_mul, forgetToSym_HBasis_singleton]
          congr 1
          have hi := ih ((n' : ℕ) - (j + 1)) (by omega)
            (Nat.toPNat ((n' : ℕ) - (j + 1)) (by omega)) rfl
          rw [hi]
          exact of_stablePsum_congr_eq (by simp only [Nat.toPNat, PNat.mk_coe]; omega) _ _
  exact hnat (n : ℕ) n rfl

/-- Over any commutative ring $R$, the forgetful homomorphism maps $\Psi_\alpha$ to
$p_{\mathrm{sort}(\alpha)} \in \Lambda_R$. -/
@[simp, grind =] theorem forgetToSym_PsiBasis (α : List ℕ+) :
    forgetToSym R (PsiBasis α : NSym R) =
      DirectSum.of _ (compWeight α) (stablePsumPart R (partitionOfComp α)) := by
  induction α with
  | nil =>
    refine SymmetricFunction.ext_specialization fun d ↦ ?_
    rw [PsiBasis_nil, map_one, map_one, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stablePsumPart]
    simp [MvPolynomial.psumPart]
  | cons a α ih =>
    rw [PsiBasis_cons, map_mul, forgetToSym_PsiGen, ih]
    refine SymmetricFunction.ext_specialization fun d ↦ ?_
    rw [map_mul, SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
      SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsum,
      coe_stableSymmetricProj_stablePsumPart, coe_stableSymmetricProj_stablePsumPart]
    simp [MvPolynomial.psumPart, partitionOfComp_parts]

/-- In finitely many variables `σ`, `forgetToMvPoly σ (PsiGen n) = MvPolynomial.psum σ R n`. -/
@[simp, grind =] theorem forgetToMvPoly_PsiGen (σ : Type*) [Fintype σ] [DecidableEq σ] (n : ℕ+) :
    forgetToMvPoly σ (PsiGen n : NSym R) = MvPolynomial.psum σ R n := by
  have hcomp : ∀ d : ℕ, forgetToMvPoly (Fin d) (PsiGen n : NSym R) =
      MvPolynomial.psum (Fin d) R n := fun d ↦ by
    rw [← specialization_forgetToSym, forgetToSym_PsiGen, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stablePsum]
  let e := Fintype.equivFin σ
  have hfin := congrArg (MvPolynomial.rename e.symm) (hcomp (Fintype.card σ))
  have hL : MvPolynomial.rename e.symm (forgetToMvPoly (Fin (Fintype.card σ)) (PsiGen n : NSym R)) =
      forgetToMvPoly σ (PsiGen n : NSym R) := by
    have hfun : (MvPolynomial.rename (R := R) e.symm).comp
        (forgetToMvPoly (Fin (Fintype.card σ))) = forgetToMvPoly σ :=
      algHom_ext fun a ↦ by simp [MvPolynomial.rename_hsymm]
    exact DFunLike.congr_fun hfun _
  have hR : MvPolynomial.rename e.symm (MvPolynomial.psum (Fin (Fintype.card σ)) R n) =
      MvPolynomial.psum σ R n := MvPolynomial.rename_psum _ R n e.symm
  exact hL.symm.trans (hfin.trans hR)

/-- In finitely many variables `σ`, `forgetToMvPoly σ (PsiBasis α) =
MvPolynomial.psumPart σ R (partitionOfComp α)`. -/
@[simp, grind =] theorem forgetToMvPoly_PsiBasis (σ : Type*) [Fintype σ] [DecidableEq σ]
    (α : List ℕ+) :
    forgetToMvPoly σ (PsiBasis α : NSym R) =
      MvPolynomial.psumPart σ R (partitionOfComp α) := by
  rw [PsiBasis_def, map_list_prod, List.map_map, MvPolynomial.psumPart]
  simp only [Function.comp_def, forgetToMvPoly_PsiGen, partitionOfComp_parts, Multiset.map_coe,
    Multiset.prod_coe, List.map_map]

end PsiGenerators

end NSym

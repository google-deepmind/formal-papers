module

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Torsion

/-!
# The First Grigorchuk Group

This module constructs the First Grigorchuk group $\Gamma \le \mathrm{Aut}(\{0, 1\}^*)$ as an
automaton group acting on the infinite binary rooted tree and establishes its foundational algebraic
and profinite properties:

1. **Automaton definition and generators (`grigorchukA`, `grigorchukB`, `grigorchukC`,
   `grigorchukD`, `grigorchukGroup`)**:
   Defined via the $5$-state invertible Mealy automaton `grigorchukAutomaton` on `Fin 5`
   ($0 \mapsto 1$, $1 \mapsto a$, $2 \mapsto b$, $3 \mapsto c$, $4 \mapsto d$), yielding
   first-level permutations and single-letter sections directly from
   `TreeAut.MealyAutomaton.restrictLetter_toTreeAut`.
2. **Defining relations, nonabelianness, and self-similarity**:
   Involutions $a^2 = b^2 = c^2 = d^2 = 1$, Klein four-group multiplication on $\{1, b, c, d\}$
   ($b c = c b = d$, $c d = d c = b$, $d b = b d = c$), explicit non-commutativity
   $a b \neq b a$, self-similarity `isSelfSimilar_grigorchukGroup`, finite generation
   `instFGGrigorchukGroup`, and residual finiteness `instResiduallyFiniteGrigorchukGroup`.
3. **Infiniteness**:
   The first-level stabilizer $K = \mathrm{St}_\Gamma(1)$ is a proper subgroup of $\Gamma$
   (since $a \notin \mathrm{St}_\Gamma(1)$), yet its first-level section homomorphism
   $g \mapsto g|_1$ maps $\{b, c, d, a b a\} \subseteq K$ onto $\{c, d, b, a\}$ and therefore
   surjects onto $\Gamma$, forcing $\Gamma$ to be infinite.
4. **Burnside torsion property (`2`-group)**:
   Every element of $\Gamma$ has order a power of $2$ (`isPGroup_two_grigorchukGroup`), hence
   `IsMulTorsion grigorchukGroup`, proved by well-founded induction on the reduced word length
   and $\{b, c, d\}$-rank over alternating words in $\{a, b, c, d\}$.

## Main declarations

- `TreeAut.Fin2.grigorchukAutomaton`, `TreeAut.Fin2.grigorchukA`, `TreeAut.Fin2.grigorchukB`,
  `TreeAut.Fin2.grigorchukC`, `TreeAut.Fin2.grigorchukD`, `TreeAut.Fin2.grigorchukGroup`
- `TreeAut.Fin2.grigorchukA_sq`, `TreeAut.Fin2.grigorchukB_sq`,
  `TreeAut.Fin2.grigorchukC_sq`, `TreeAut.Fin2.grigorchukD_sq`,
  `TreeAut.Fin2.grigorchukB_mul_grigorchukC`, `TreeAut.Fin2.grigorchukC_mul_grigorchukD`,
  `TreeAut.Fin2.grigorchukD_mul_grigorchukB`, `TreeAut.Fin2.grigorchukA_mul_grigorchukB_ne`
- `TreeAut.Fin2.instFGGrigorchukGroup`, `TreeAut.Fin2.isSelfSimilar_grigorchukGroup`,
  `TreeAut.Fin2.instResiduallyFiniteGrigorchukGroup`, `TreeAut.Fin2.instInfiniteGrigorchukGroup`,
  `TreeAut.Fin2.isPGroup_two_grigorchukGroup`, `TreeAut.Fin2.isMulTorsion_grigorchukGroup`
-/

@[expose] public section

namespace TreeAut

namespace Fin2

/-! ### 1. Automaton Definition and Generators -/

section GrigorchukAutomaton

/-- The $5$-state invertible Mealy automaton on `Fin 2` generating the First Grigorchuk group,
with states `0 ↦ 1`, `1 ↦ a`, `2 ↦ b`, `3 ↦ c`, `4 ↦ d`. -/
def grigorchukAutomaton : MealyAutomaton (Fin 5) (Fin 2) where
  output
    | 0 => 1
    | 1 => Equiv.swap 0 1
    | 2 => 1
    | 3 => 1
    | 4 => 1
  step
    | 0, _ => 0
    | 1, _ => 0
    | 2, 0 => 1
    | 2, 1 => 3
    | 3, 0 => 1
    | 3, 1 => 4
    | 4, 0 => 0
    | 4, 1 => 2

/-- Generator $a \in \mathrm{Aut}(\{0, 1\}^*)$ of the First Grigorchuk group, swapping the two
first-level subtrees rigidly. -/
def grigorchukA : TreeAut (Fin 2) := grigorchukAutomaton.toTreeAut 1

/-- Generator $b \in \mathrm{Aut}(\{0, 1\}^*)$ of the First Grigorchuk group, fixing level $1$ with
sections $b|_0 = a$ and $b|_1 = c$. -/
def grigorchukB : TreeAut (Fin 2) := grigorchukAutomaton.toTreeAut 2

/-- Generator $c \in \mathrm{Aut}(\{0, 1\}^*)$ of the First Grigorchuk group, fixing level $1$ with
sections $c|_0 = a$ and $c|_1 = d$. -/
def grigorchukC : TreeAut (Fin 2) := grigorchukAutomaton.toTreeAut 3

/-- Generator $d \in \mathrm{Aut}(\{0, 1\}^*)$ of the First Grigorchuk group, fixing level $1$ with
sections $d|_0 = 1$ and $d|_1 = b$. -/
def grigorchukD : TreeAut (Fin 2) := grigorchukAutomaton.toTreeAut 4

/-- Definitional unfolding of `grigorchukA`. -/
theorem grigorchukA_def : grigorchukA = grigorchukAutomaton.toTreeAut 1 := rfl

/-- Definitional unfolding of `grigorchukB`. -/
theorem grigorchukB_def : grigorchukB = grigorchukAutomaton.toTreeAut 2 := rfl

/-- Definitional unfolding of `grigorchukC`. -/
theorem grigorchukC_def : grigorchukC = grigorchukAutomaton.toTreeAut 3 := rfl

/-- Definitional unfolding of `grigorchukD`. -/
theorem grigorchukD_def : grigorchukD = grigorchukAutomaton.toTreeAut 4 := rfl

private theorem toTreeAut_grigorchukAutomaton_zero :
    grigorchukAutomaton.toTreeAut 0 = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x u ih =>
    change grigorchukAutomaton.toTreeAut 0 (x :: u) = x :: u
    rw [apply_cons, MealyAutomaton.firstLevelPerm_toTreeAut,
      MealyAutomaton.restrictLetter_toTreeAut]
    have hout : grigorchukAutomaton.output 0 = 1 := rfl
    have hstep : grigorchukAutomaton.step 0 x = 0 := rfl
    rw [hout, hstep, Equiv.Perm.one_apply, ih, one_apply]

/-- First-level permutation of `grigorchukA` is `Equiv.swap 0 1`. -/
@[simp, grind =]
theorem firstLevelPerm_grigorchukA : grigorchukA.firstLevelPerm = Equiv.swap 0 1 := by
  simp [grigorchukA, grigorchukAutomaton]

/-- First-level permutation of `grigorchukB` is `1`. -/
@[simp, grind =]
theorem firstLevelPerm_grigorchukB : grigorchukB.firstLevelPerm = 1 := by
  simp [grigorchukB, grigorchukAutomaton]

/-- First-level permutation of `grigorchukC` is `1`. -/
@[simp, grind =]
theorem firstLevelPerm_grigorchukC : grigorchukC.firstLevelPerm = 1 := by
  simp [grigorchukC, grigorchukAutomaton]

/-- First-level permutation of `grigorchukD` is `1`. -/
@[simp, grind =]
theorem firstLevelPerm_grigorchukD : grigorchukD.firstLevelPerm = 1 := by
  simp [grigorchukD, grigorchukAutomaton]

/-- Every first-level section of `grigorchukA` is `1`. -/
@[simp, grind =]
theorem restrictLetter_grigorchukA (x : Fin 2) : grigorchukA.restrictLetter x = 1 := by
  fin_cases x
  · change (grigorchukAutomaton.toTreeAut 1).restrictLetter 0 = 1
    rw [MealyAutomaton.restrictLetter_toTreeAut]
    exact toTreeAut_grigorchukAutomaton_zero
  · change (grigorchukAutomaton.toTreeAut 1).restrictLetter 1 = 1
    rw [MealyAutomaton.restrictLetter_toTreeAut]
    exact toTreeAut_grigorchukAutomaton_zero

/-- Section of `grigorchukB` at `0` is `grigorchukA`. -/
@[simp, grind =]
theorem restrictLetter_grigorchukB_zero : grigorchukB.restrictLetter 0 = grigorchukA := by
  simp [grigorchukB, grigorchukA, grigorchukAutomaton]

/-- Section of `grigorchukB` at `1` is `grigorchukC`. -/
@[simp, grind =]
theorem restrictLetter_grigorchukB_one : grigorchukB.restrictLetter 1 = grigorchukC := by
  simp [grigorchukB, grigorchukC, grigorchukAutomaton]

/-- Section of `grigorchukC` at `0` is `grigorchukA`. -/
@[simp, grind =]
theorem restrictLetter_grigorchukC_zero : grigorchukC.restrictLetter 0 = grigorchukA := by
  simp [grigorchukC, grigorchukA, grigorchukAutomaton]

/-- Section of `grigorchukC` at `1` is `grigorchukD`. -/
@[simp, grind =]
theorem restrictLetter_grigorchukC_one : grigorchukC.restrictLetter 1 = grigorchukD := by
  simp [grigorchukC, grigorchukD, grigorchukAutomaton]

/-- Section of `grigorchukD` at `0` is `1`. -/
@[simp, grind =]
theorem restrictLetter_grigorchukD_zero : grigorchukD.restrictLetter 0 = 1 := by
  change (grigorchukAutomaton.toTreeAut 4).restrictLetter 0 = 1
  rw [MealyAutomaton.restrictLetter_toTreeAut]
  exact toTreeAut_grigorchukAutomaton_zero

/-- Section of `grigorchukD` at `1` is `grigorchukB`. -/
@[simp, grind =]
theorem restrictLetter_grigorchukD_one : grigorchukD.restrictLetter 1 = grigorchukB := by
  simp [grigorchukD, grigorchukB, grigorchukAutomaton]

/-- The First Grigorchuk group $\Gamma = \langle a, b, c, d \rangle \le \mathrm{Aut}(\{0, 1\}^*)$.
-/
def grigorchukGroup : Subgroup (TreeAut (Fin 2)) :=
  Subgroup.closure {grigorchukA, grigorchukB, grigorchukC, grigorchukD}

/-- Definitional unfolding of `grigorchukGroup`. -/
theorem grigorchukGroup_def :
    grigorchukGroup =
      Subgroup.closure {grigorchukA, grigorchukB, grigorchukC, grigorchukD} := rfl

/-- Generator `grigorchukA` belongs to `grigorchukGroup`. -/
@[simp]
theorem grigorchukA_mem_grigorchukGroup : grigorchukA ∈ grigorchukGroup :=
  Subgroup.subset_closure (by simp)

/-- Generator `grigorchukB` belongs to `grigorchukGroup`. -/
@[simp]
theorem grigorchukB_mem_grigorchukGroup : grigorchukB ∈ grigorchukGroup :=
  Subgroup.subset_closure (by simp)

/-- Generator `grigorchukC` belongs to `grigorchukGroup`. -/
@[simp]
theorem grigorchukC_mem_grigorchukGroup : grigorchukC ∈ grigorchukGroup :=
  Subgroup.subset_closure (by simp)

/-- Generator `grigorchukD` belongs to `grigorchukGroup`. -/
@[simp]
theorem grigorchukD_mem_grigorchukGroup : grigorchukD ∈ grigorchukGroup :=
  Subgroup.subset_closure (by simp)

/-- Equivalence between `grigorchukGroup` and `grigorchukAutomaton.automatonGroup`. -/
theorem grigorchukGroup_eq_automatonGroup :
    grigorchukGroup = grigorchukAutomaton.automatonGroup := by
  refine le_antisymm (Subgroup.closure_le _ |>.mpr ?_) (Subgroup.closure_le _ |>.mpr ?_)
  · rintro g (rfl | rfl | rfl | rfl)
    · exact grigorchukAutomaton.toTreeAut_mem_automatonGroup 1
    · exact grigorchukAutomaton.toTreeAut_mem_automatonGroup 2
    · exact grigorchukAutomaton.toTreeAut_mem_automatonGroup 3
    · exact grigorchukAutomaton.toTreeAut_mem_automatonGroup 4
  · rintro _ ⟨q, rfl⟩
    fin_cases q
    · dsimp; rw [toTreeAut_grigorchukAutomaton_zero]; exact Subgroup.one_mem _
    · exact grigorchukA_mem_grigorchukGroup
    · exact grigorchukB_mem_grigorchukGroup
    · exact grigorchukC_mem_grigorchukGroup
    · exact grigorchukD_mem_grigorchukGroup

end GrigorchukAutomaton

/-! ### 2. Defining Relations, Witnesses, Self-Similarity, and Residual Finiteness -/

section RelationsAndResiduallyFinite

private theorem treeAut_ext_firstLevel {g h : TreeAut (Fin 2)}
    (hperm : g.firstLevelPerm = h.firstLevelPerm)
    (hsec : ∀ x : Fin 2, g.restrictLetter x = h.restrictLetter x) : g = h := by
  rw [← wreathMk_firstLevelPerm_restrictLetter g, ← wreathMk_firstLevelPerm_restrictLetter h,
    hperm, funext hsec]

private theorem grigorchukA_apply_apply (w : List (Fin 2)) :
    grigorchukA (grigorchukA w) = w := by
  cases w with
  | nil => simp
  | cons y u =>
    fin_cases y
    · change grigorchukA (grigorchukA (0 :: u)) = 0 :: u
      rw [apply_cons, firstLevelPerm_grigorchukA, restrictLetter_grigorchukA,
        Equiv.swap_apply_left, one_apply, apply_cons, firstLevelPerm_grigorchukA,
        restrictLetter_grigorchukA, Equiv.swap_apply_right, one_apply]
    · change grigorchukA (grigorchukA (1 :: u)) = 1 :: u
      rw [apply_cons, firstLevelPerm_grigorchukA, restrictLetter_grigorchukA,
        Equiv.swap_apply_right, one_apply, apply_cons, firstLevelPerm_grigorchukA,
        restrictLetter_grigorchukA, Equiv.swap_apply_left, one_apply]

private theorem grigorchuk_bcd_relations_word (w : List (Fin 2)) :
    grigorchukB w = grigorchukC (grigorchukD w) ∧
    grigorchukC w = grigorchukD (grigorchukB w) ∧
    grigorchukD w = grigorchukB (grigorchukC w) ∧
    grigorchukB (grigorchukB w) = w ∧
    grigorchukC (grigorchukC w) = w ∧
    grigorchukD (grigorchukD w) = w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    fin_cases x
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change grigorchukB (0 :: w) = grigorchukC (grigorchukD (0 :: w))
        simp
      · change grigorchukC (0 :: w) = grigorchukD (grigorchukB (0 :: w))
        simp
      · change grigorchukD (0 :: w) = grigorchukB (grigorchukC (0 :: w))
        simp [grigorchukA_apply_apply]
      · change grigorchukB (grigorchukB (0 :: w)) = 0 :: w
        simp [grigorchukA_apply_apply]
      · change grigorchukC (grigorchukC (0 :: w)) = 0 :: w
        simp [grigorchukA_apply_apply]
      · change grigorchukD (grigorchukD (0 :: w)) = 0 :: w
        simp
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change grigorchukB (1 :: w) = grigorchukC (grigorchukD (1 :: w))
        simpa using congrArg ((1 : Fin 2) :: ·) ih.2.1
      · change grigorchukC (1 :: w) = grigorchukD (grigorchukB (1 :: w))
        simpa using congrArg ((1 : Fin 2) :: ·) ih.2.2.1
      · change grigorchukD (1 :: w) = grigorchukB (grigorchukC (1 :: w))
        simpa using congrArg ((1 : Fin 2) :: ·) ih.1
      · change grigorchukB (grigorchukB (1 :: w)) = 1 :: w
        simpa using congrArg ((1 : Fin 2) :: ·) ih.2.2.2.2.1
      · change grigorchukC (grigorchukC (1 :: w)) = 1 :: w
        simpa using congrArg ((1 : Fin 2) :: ·) ih.2.2.2.2.2
      · change grigorchukD (grigorchukD (1 :: w)) = 1 :: w
        simpa using congrArg ((1 : Fin 2) :: ·) ih.2.2.2.1

/-- The generator $a$ has order dividing $2$: $a^2 = 1$. -/
@[simp]
theorem grigorchukA_sq : grigorchukA ^ 2 = 1 := by
  rw [sq]
  refine treeAut_ext_firstLevel (by simp) fun x ↦ by
    fin_cases x <;> simp

/-- The generator $a$ is self-inverse: $a^{-1} = a$. -/
@[simp]
theorem grigorchukA_inv : grigorchukA⁻¹ = grigorchukA :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using grigorchukA_sq)

/-- The generator $b$ has order dividing $2$: $b^2 = 1$. -/
@[simp]
theorem grigorchukB_sq : grigorchukB ^ 2 = 1 := by
  ext1 w
  exact (grigorchuk_bcd_relations_word w).2.2.2.1

/-- The generator $b$ is self-inverse: $b^{-1} = b$. -/
@[simp]
theorem grigorchukB_inv : grigorchukB⁻¹ = grigorchukB :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using grigorchukB_sq)

/-- The generator $c$ has order dividing $2$: $c^2 = 1$. -/
@[simp]
theorem grigorchukC_sq : grigorchukC ^ 2 = 1 := by
  ext1 w
  exact (grigorchuk_bcd_relations_word w).2.2.2.2.1

/-- The generator $c$ is self-inverse: $c^{-1} = c$. -/
@[simp]
theorem grigorchukC_inv : grigorchukC⁻¹ = grigorchukC :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using grigorchukC_sq)

/-- The generator $d$ has order dividing $2$: $d^2 = 1$. -/
@[simp]
theorem grigorchukD_sq : grigorchukD ^ 2 = 1 := by
  ext1 w
  exact (grigorchuk_bcd_relations_word w).2.2.2.2.2

/-- The generator $d$ is self-inverse: $d^{-1} = d$. -/
@[simp]
theorem grigorchukD_inv : grigorchukD⁻¹ = grigorchukD :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using grigorchukD_sq)

/-- Klein four-group relation $b c = d$. -/
@[simp]
theorem grigorchukB_mul_grigorchukC : grigorchukB * grigorchukC = grigorchukD := by
  ext1 w
  exact (grigorchuk_bcd_relations_word w).2.2.1.symm

/-- Klein four-group relation $c d = b$. -/
@[simp]
theorem grigorchukC_mul_grigorchukD : grigorchukC * grigorchukD = grigorchukB := by
  ext1 w
  exact (grigorchuk_bcd_relations_word w).1.symm

/-- Klein four-group relation $d b = c$. -/
@[simp]
theorem grigorchukD_mul_grigorchukB : grigorchukD * grigorchukB = grigorchukC := by
  ext1 w
  exact (grigorchuk_bcd_relations_word w).2.1.symm

/-- Klein four-group relation $c b = d$. -/
@[simp]
theorem grigorchukC_mul_grigorchukB : grigorchukC * grigorchukB = grigorchukD := by
  calc
    grigorchukC * grigorchukB = grigorchukC * (grigorchukC * grigorchukD) := by
      rw [grigorchukC_mul_grigorchukD]
    _ = (grigorchukC * grigorchukC) * grigorchukD := (mul_assoc _ _ _).symm
    _ = grigorchukD := by rw [← sq, grigorchukC_sq, one_mul]

/-- Klein four-group relation $d c = b$. -/
@[simp]
theorem grigorchukD_mul_grigorchukC : grigorchukD * grigorchukC = grigorchukB := by
  calc
    grigorchukD * grigorchukC = grigorchukD * (grigorchukD * grigorchukB) := by
      rw [grigorchukD_mul_grigorchukB]
    _ = (grigorchukD * grigorchukD) * grigorchukB := (mul_assoc _ _ _).symm
    _ = grigorchukB := by rw [← sq, grigorchukD_sq, one_mul]

/-- Klein four-group relation $b d = c$. -/
@[simp]
theorem grigorchukB_mul_grigorchukD : grigorchukB * grigorchukD = grigorchukC := by
  calc
    grigorchukB * grigorchukD = grigorchukB * (grigorchukB * grigorchukC) := by
      rw [grigorchukB_mul_grigorchukC]
    _ = (grigorchukB * grigorchukB) * grigorchukC := (mul_assoc _ _ _).symm
    _ = grigorchukC := by rw [← sq, grigorchukB_sq, one_mul]

/-- The generators $a$ and $b$ are distinct. -/
theorem grigorchukA_ne_grigorchukB : grigorchukA ≠ grigorchukB := fun h ↦ by
  have h1 := congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) h
  simp at h1

/-- The generator $a$ is non-identity. -/
theorem grigorchukA_ne_one : grigorchukA ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun g : TreeAut (Fin 2) ↦ g.firstLevelPerm 0) h
  simp at h1

/-- The generator $b$ is non-identity. -/
theorem grigorchukB_ne_one : grigorchukB ≠ 1 := fun h ↦
  grigorchukA_ne_one (by simpa using congrArg (fun g : TreeAut (Fin 2) ↦ g.restrictLetter 0) h)

/-- The generator $c$ is non-identity. -/
theorem grigorchukC_ne_one : grigorchukC ≠ 1 := fun h ↦
  grigorchukA_ne_one (by simpa using congrArg (fun g : TreeAut (Fin 2) ↦ g.restrictLetter 0) h)

/-- The generator $d$ is non-identity. -/
theorem grigorchukD_ne_one : grigorchukD ≠ 1 := fun h ↦
  grigorchukB_ne_one (by simpa using congrArg (fun g : TreeAut (Fin 2) ↦ g.restrictLetter 1) h)

/-- The generator $a$ has exact order $2$ in `TreeAut (Fin 2)`. -/
theorem orderOf_grigorchukA : orderOf grigorchukA = 2 :=
  orderOf_eq_prime grigorchukA_sq grigorchukA_ne_one

/-- The generators $a$ and $b$ do not commute, witnessing that `grigorchukGroup` is nonabelian. -/
theorem grigorchukA_mul_grigorchukB_ne :
    grigorchukA * grigorchukB ≠ grigorchukB * grigorchukA := fun h ↦ by
  have h0 := congrArg (fun g : TreeAut (Fin 2) ↦ g.restrictLetter 0) h
  simp only [restrictLetter_mul, firstLevelPerm_grigorchukB, Equiv.Perm.one_apply,
    restrictLetter_grigorchukA, restrictLetter_grigorchukB_zero, one_mul,
    firstLevelPerm_grigorchukA, Equiv.swap_apply_left, restrictLetter_grigorchukB_one,
    mul_one] at h0
  exact grigorchukA_ne_one <| by
    simpa using (congrArg (fun g : TreeAut (Fin 2) ↦ g.restrictLetter 0) h0).symm

/-- The First Grigorchuk group is nonabelian. -/
theorem not_isMulCommutative_grigorchukGroup : ¬ IsMulCommutative grigorchukGroup := fun h ↦ by
  have hcomm := (isMulCommutative_iff.mp h)
    ⟨grigorchukA, grigorchukA_mem_grigorchukGroup⟩
    ⟨grigorchukB, grigorchukB_mem_grigorchukGroup⟩
  exact grigorchukA_mul_grigorchukB_ne (congrArg Subtype.val hcomm)

/-- The First Grigorchuk group is finitely generated. -/
instance instFGGrigorchukGroup : Group.FG grigorchukGroup := by
  rw [grigorchukGroup_def]
  infer_instance

/-- The First Grigorchuk group is a self-similar subgroup of `TreeAut (Fin 2)`. -/
theorem isSelfSimilar_grigorchukGroup : IsSelfSimilar grigorchukGroup := by
  rw [grigorchukGroup_eq_automatonGroup]
  exact grigorchukAutomaton.isSelfSimilar_automatonGroup

/-- The First Grigorchuk group is residually finite. -/
instance instResiduallyFiniteGrigorchukGroup : Group.ResiduallyFinite grigorchukGroup := by
  rw [Group.residuallyFinite_iff_forall_finiteIndex]
  intro ⟨g, hg⟩ hmem
  ext1
  change g = 1
  rw [← Subgroup.mem_bot, ← iInf_levelStabilizer_eq_bot grigorchukGroup, Subgroup.mem_iInf]
  intro n
  exact hmem ((levelStabilizer grigorchukGroup n).subgroupOf grigorchukGroup)

end RelationsAndResiduallyFinite

/-! ### 3. Infiniteness via Self-Replication of the First-Level Stabilizer -/

section InfiniteGrigorchuk

private def grigorchukStabOneHom :
    ((levelStabilizer grigorchukGroup 1).subgroupOf grigorchukGroup) →* grigorchukGroup where
  toFun g :=
    ⟨g.val.val.restrictLetter 1,
      (isSelfSimilar_iff_forall_restrictLetter grigorchukGroup).mp
        isSelfSimilar_grigorchukGroup g.val.val g.val.property 1⟩
  map_one' := Subtype.ext (one_restrictLetter 1)
  map_mul' g₁ g₂ := Subtype.ext <| by
    have hperm : g₂.val.val.firstLevelPerm = 1 :=
      (mem_levelStabilizer_one_iff.mp g₂.property).2
    change (g₁.val.val * g₂.val.val).restrictLetter 1 =
      g₁.val.val.restrictLetter 1 * g₂.val.val.restrictLetter 1
    rw [restrictLetter_mul, hperm, Equiv.Perm.one_apply]

private theorem grigorchukStabOneHom_surjective :
    Function.Surjective grigorchukStabOneHom := by
  let S : Set grigorchukGroup :=
    { ⟨grigorchukA, grigorchukA_mem_grigorchukGroup⟩,
      ⟨grigorchukB, grigorchukB_mem_grigorchukGroup⟩,
      ⟨grigorchukC, grigorchukC_mem_grigorchukGroup⟩,
      ⟨grigorchukD, grigorchukD_mem_grigorchukGroup⟩ }
  have hrange : Subgroup.closure S = ⊤ := by
    refine eq_top_iff.mpr fun ⟨g, hg⟩ htop ↦ ?_
    clear htop
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact Subgroup.subset_closure (by simp [S])
      · exact Subgroup.subset_closure (by simp [S])
      · exact Subgroup.subset_closure (by simp [S])
      · exact Subgroup.subset_closure (by simp [S])
    | one => exact Subgroup.one_mem _
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ : grigorchukGroup) * ⟨y, hy⟩ ∈ Subgroup.closure S
      exact Subgroup.mul_mem _ ihx ihy
    | inv x hx ihx =>
      change (⟨x, hx⟩ : grigorchukGroup)⁻¹ ∈ Subgroup.closure S
      exact Subgroup.inv_mem _ ihx
  rw [← MonoidHom.range_eq_top, ← top_le_iff, ← hrange, Subgroup.closure_le]
  rintro x (rfl | rfl | rfl | rfl)
  · have hmem_aba :
        grigorchukA * grigorchukB * grigorchukA ∈ levelStabilizer grigorchukGroup 1 :=
      mem_levelStabilizer_one_iff.mpr
        ⟨grigorchukGroup.mul_mem (grigorchukGroup.mul_mem grigorchukA_mem_grigorchukGroup
          grigorchukB_mem_grigorchukGroup) grigorchukA_mem_grigorchukGroup,
          by simp [mul_assoc]⟩
    refine ⟨⟨⟨_, hmem_aba.1⟩, hmem_aba⟩, Subtype.ext ?_⟩
    simp [grigorchukStabOneHom, mul_assoc]
  · have hmem_d : grigorchukD ∈ levelStabilizer grigorchukGroup 1 :=
      mem_levelStabilizer_one_iff.mpr ⟨grigorchukD_mem_grigorchukGroup, by simp⟩
    exact ⟨⟨⟨grigorchukD, hmem_d.1⟩, hmem_d⟩,
      Subtype.ext (by simp [grigorchukStabOneHom])⟩
  · have hmem_b : grigorchukB ∈ levelStabilizer grigorchukGroup 1 :=
      mem_levelStabilizer_one_iff.mpr ⟨grigorchukB_mem_grigorchukGroup, by simp⟩
    exact ⟨⟨⟨grigorchukB, hmem_b.1⟩, hmem_b⟩,
      Subtype.ext (by simp [grigorchukStabOneHom])⟩
  · have hmem_c : grigorchukC ∈ levelStabilizer grigorchukGroup 1 :=
      mem_levelStabilizer_one_iff.mpr ⟨grigorchukC_mem_grigorchukGroup, by simp⟩
    exact ⟨⟨⟨grigorchukC, hmem_c.1⟩, hmem_c⟩,
      Subtype.ext (by simp [grigorchukStabOneHom])⟩

/-- The First Grigorchuk group is infinite. -/
instance instInfiniteGrigorchukGroup : Infinite grigorchukGroup := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let K : Subgroup grigorchukGroup := (levelStabilizer grigorchukGroup 1).subgroupOf grigorchukGroup
  have hK_lt : K < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have ha_mem : (⟨grigorchukA, grigorchukA_mem_grigorchukGroup⟩ : grigorchukGroup) ∈ K :=
      htop.symm ▸ Subgroup.mem_top _
    have hperm : grigorchukA.firstLevelPerm = 1 :=
      (mem_levelStabilizer_one_iff.mp ha_mem).2
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) hperm
    simp at h0
  have hcard_lt : Nat.card K < Nat.card grigorchukGroup := by
    simpa [Nat.card_congr (Equiv.Set.univ grigorchukGroup)] using Subgroup.card_lt_of_lt hK_lt
  have hcard_le : Nat.card grigorchukGroup ≤ Nat.card K :=
    Nat.card_le_card_of_surjective grigorchukStabOneHom grigorchukStabOneHom_surjective
  omega

end InfiniteGrigorchuk

/-! ### 4. Burnside Torsion Property (`2`-Group) -/

section GrigorchukTorsion

private inductive GrigorchukLetter : Type
  | a | b | c | d
  deriving DecidableEq

private def evalLetter : GrigorchukLetter → TreeAut (Fin 2)
  | .a => grigorchukA
  | .b => grigorchukB
  | .c => grigorchukC
  | .d => grigorchukD

private def evalWord (w : List GrigorchukLetter) : TreeAut (Fin 2) :=
  (w.map evalLetter).prod

@[simp]
private theorem evalWord_nil : evalWord [] = 1 := rfl

@[simp]
private theorem evalWord_cons (x : GrigorchukLetter) (w : List GrigorchukLetter) :
    evalWord (x :: w) = evalLetter x * evalWord w := rfl

@[simp]
private theorem evalWord_append (u v : List GrigorchukLetter) :
    evalWord (u ++ v) = evalWord u * evalWord v := by
  simp [evalWord]

private theorem evalWord_reverse (u : List GrigorchukLetter) :
    evalWord u.reverse = (evalWord u)⁻¹ := by
  induction u with
  | nil => simp
  | cons l u ih =>
    have hl : evalLetter l * evalLetter l = 1 := by
      cases l <;> simp [evalLetter, ← sq]
    have hlinv : (evalLetter l)⁻¹ = evalLetter l := inv_eq_of_mul_eq_one_left hl
    simp [evalWord_append, mul_inv_rev, ih, hlinv]

private theorem exists_evalWord_eq {g : TreeAut (Fin 2)} (hg : g ∈ grigorchukGroup) :
    ∃ w : List GrigorchukLetter, evalWord w = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨[.a], by simp [evalLetter]⟩
    · exact ⟨[.b], by simp [evalLetter]⟩
    · exact ⟨[.c], by simp [evalLetter]⟩
    · exact ⟨[.d], by simp [evalLetter]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨u, rfl⟩ := ihx
    obtain ⟨v, rfl⟩ := ihy
    exact ⟨u ++ v, evalWord_append u v⟩
  | inv x _ ihx =>
    obtain ⟨u, rfl⟩ := ihx
    exact ⟨u.reverse, evalWord_reverse u⟩

private def consReduce (x : GrigorchukLetter) : List GrigorchukLetter → List GrigorchukLetter
  | [] => [x]
  | y :: rest =>
    if x = y then rest
    else match x, y with
    | .b, .c => .d :: rest
    | .c, .b => .d :: rest
    | .c, .d => .b :: rest
    | .d, .c => .b :: rest
    | .d, .b => .c :: rest
    | .b, .d => .c :: rest
    | _, _ => x :: y :: rest

private def reduceWord : List GrigorchukLetter → List GrigorchukLetter
  | [] => []
  | x :: w => consReduce x (reduceWord w)

private def IsAlternating : List GrigorchukLetter → Prop
  | [] => True
  | [_] => True
  | .a :: y :: rest => y ≠ .a ∧ IsAlternating (y :: rest)
  | _ :: y :: rest => y = .a ∧ IsAlternating (y :: rest)

private theorem consReduce_length_le (x : GrigorchukLetter) (w : List GrigorchukLetter) :
    (consReduce x w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [consReduce]
  | cons y rest =>
    by_cases hxy : x = y
    · subst hxy; simp [consReduce]; omega
    · cases x <;> cases y
      all_goals try exact False.elim (hxy rfl)
      all_goals simp [consReduce, hxy]

private theorem evalWord_consReduce (x : GrigorchukLetter) (w : List GrigorchukLetter) :
    evalWord (consReduce x w) = evalLetter x * evalWord w := by
  cases w with
  | nil => simp [consReduce]
  | cons y rest =>
    by_cases hxy : x = y
    · subst hxy
      have hx : evalLetter x * evalLetter x = 1 := by cases x <;> simp [evalLetter, ← sq]
      simp [consReduce, ← mul_assoc, hx]
    · cases x <;> cases y
      all_goals try exact absurd rfl hxy
      all_goals simp [consReduce, evalLetter, ← mul_assoc, hxy]

private theorem isAlternating_consReduce (x : GrigorchukLetter) {w : List GrigorchukLetter}
    (hw : IsAlternating w) : IsAlternating (consReduce x w) := by
  cases w with
  | nil => simp [consReduce, IsAlternating]
  | cons y rest =>
    by_cases hxy : x = y
    · subst hxy
      simp only [consReduce, ↓reduceIte]
      cases rest with
      | nil => simp [IsAlternating]
      | cons z rest' => cases x <;> exact hw.2
    · cases x <;> cases y <;> simp only [consReduce, hxy, ↓reduceIte, IsAlternating] at hw ⊢
      · exact absurd rfl hxy
      · exact ⟨by decide, hw⟩
      · exact ⟨by decide, hw⟩
      · exact ⟨by decide, hw⟩
      · exact ⟨trivial, hw⟩
      · exact absurd rfl hxy
      · cases rest with
        | nil => simp [IsAlternating]
        | cons z rest' => exact ⟨hw.1, hw.2⟩
      · cases rest with
        | nil => simp [IsAlternating]
        | cons z rest' => exact ⟨hw.1, hw.2⟩
      · exact ⟨trivial, hw⟩
      · cases rest with
        | nil => simp [IsAlternating]
        | cons z rest' => exact ⟨hw.1, hw.2⟩
      · exact absurd rfl hxy
      · cases rest with
        | nil => simp [IsAlternating]
        | cons z rest' => exact ⟨hw.1, hw.2⟩
      · exact ⟨trivial, hw⟩
      · cases rest with
        | nil => simp [IsAlternating]
        | cons z rest' => exact ⟨hw.1, hw.2⟩
      · cases rest with
        | nil => simp [IsAlternating]
        | cons z rest' => exact ⟨hw.1, hw.2⟩
      · exact absurd rfl hxy

private theorem evalWord_reduceWord (w : List GrigorchukLetter) :
    evalWord (reduceWord w) = evalWord w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [reduceWord, evalWord_consReduce, ih]

private theorem reduceWord_length_le (w : List GrigorchukLetter) :
    (reduceWord w).length ≤ w.length := by
  induction w with
  | nil => simp [reduceWord]
  | cons x w ih => exact (consReduce_length_le x _).trans (Nat.succ_le_succ ih)

private theorem isAlternating_reduceWord (w : List GrigorchukLetter) :
    IsAlternating (reduceWord w) := by
  induction w with
  | nil => simp [reduceWord, IsAlternating]
  | cons x w ih => exact isAlternating_consReduce x ih

private theorem isAlternating_tail {x : GrigorchukLetter} {w : List GrigorchukLetter}
    (h : IsAlternating (x :: w)) : IsAlternating w := by
  cases w with
  | nil => simp [IsAlternating]
  | cons y rest => cases x <;> exact h.2

private def letterPerm : GrigorchukLetter → Equiv.Perm (Fin 2)
  | .a => Equiv.swap 0 1
  | .b => 1
  | .c => 1
  | .d => 1

private theorem firstLevelPerm_evalLetter (x : GrigorchukLetter) :
    (evalLetter x).firstLevelPerm = letterPerm x := by
  cases x <;> simp [evalLetter, letterPerm]

private def letterSec (x : GrigorchukLetter) (i : Fin 2) : List GrigorchukLetter :=
  match x, i with
  | .a, _ => []
  | .b, 0 => [.a]
  | .b, 1 => [.c]
  | .c, 0 => [.a]
  | .c, 1 => [.d]
  | .d, 0 => []
  | .d, 1 => [.b]

private theorem evalWord_letterSec (x : GrigorchukLetter) (i : Fin 2) :
    evalWord (letterSec x i) = (evalLetter x).restrictLetter i := by
  fin_cases i <;> cases x <;> simp [letterSec, evalLetter]

private def wordSections : List GrigorchukLetter →
    Equiv.Perm (Fin 2) × List GrigorchukLetter × List GrigorchukLetter
  | [] => (1, [], [])
  | x :: w =>
    let (σ, s0, s1) := wordSections w
    (letterPerm x * σ, letterSec x (σ 0) ++ s0, letterSec x (σ 1) ++ s1)

private theorem wordSections_spec (w : List GrigorchukLetter) :
    (evalWord w).firstLevelPerm = (wordSections w).1 ∧
    (evalWord w).restrictLetter 0 = evalWord (wordSections w).2.1 ∧
    (evalWord w).restrictLetter 1 = evalWord (wordSections w).2.2 := by
  induction w with
  | nil => simp [wordSections]
  | cons x w ih =>
    rcases hws : wordSections w with ⟨σ, s0, s1⟩
    rw [hws] at ih
    dsimp only at ih
    obtain ⟨hperm, hs0, hs1⟩ := ih
    simp only [wordSections, hws, evalWord_cons, firstLevelPerm_mul, firstLevelPerm_evalLetter,
      hperm, restrictLetter_mul, ← hs0, ← hs1, evalWord_append, evalWord_letterSec, and_self]

private theorem wordSections_perm (w : List GrigorchukLetter) :
    (wordSections w).1 = if w.count .a % 2 = 0 then 1 else Equiv.swap 0 1 := by
  induction w with
  | nil => simp [wordSections]
  | cons x w ih =>
    rcases hws : wordSections w with ⟨σ, s0, s1⟩
    rw [hws] at ih
    dsimp only at ih
    have hsw : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := by
      ext i; fin_cases i <;> simp
    cases x
    · simp only [wordSections, hws, letterPerm, ih, List.count_cons_self]
      split_ifs with h₁ h₂ h₂
      · exfalso; omega
      · rfl
      · exact hsw
      · exfalso; omega
    · simp only [wordSections, hws, letterPerm, one_mul, ih,
        List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .a)]
    · simp only [wordSections, hws, letterPerm, one_mul, ih,
        List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .a)]
    · simp only [wordSections, hws, letterPerm, one_mul, ih,
        List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .a)]

private def wordRank (w : List GrigorchukLetter) : ℕ :=
  if .d ∈ w then 0 else if .c ∈ w then 1 else 2

private theorem mem_iff_count_pos {x : GrigorchukLetter} {w : List GrigorchukLetter} :
    x ∈ w ↔ 0 < w.count x :=
  ⟨fun h ↦ List.count_pos_iff.mpr h, fun h ↦ List.count_pos_iff.mp h⟩

private theorem count_non_a_eq (w : List GrigorchukLetter) :
    w.count .b + w.count .c + w.count .d = w.length - w.count .a := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hle : w.count .a ≤ w.length := List.count_le_length
    cases x <;> simp only [List.count_cons_self,
      List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
      List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
      List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
      List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .a),
      List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
      List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d),
      List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .a),
      List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
      List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d),
      List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .a),
      List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
      List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c),
      List.length_cons] <;> omega

private theorem wordSections_counts (w : List GrigorchukLetter) :
    (wordSections w).2.1.length ≤ w.count .b + w.count .c + w.count .d ∧
    (wordSections w).2.2.length ≤ w.count .b + w.count .c + w.count .d ∧
    (wordSections w).2.1.length + (wordSections w).2.2.length ≤
      2 * (w.count .b + w.count .c) + w.count .d ∧
    (wordSections w).2.1.count .d + (wordSections w).2.2.count .d = w.count .c ∧
    (wordSections w).2.1.count .c + (wordSections w).2.2.count .c = w.count .b ∧
    (wordSections w).2.1.count .b + (wordSections w).2.2.count .b = w.count .d := by
  induction w with
  | nil => simp [wordSections]
  | cons x w ih =>
    rcases hws : wordSections w with ⟨σ, s0, s1⟩
    rw [hws] at ih
    dsimp only at ih
    have h01 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
        rw [Fin.ext_iff, Fin.ext_iff]
        change (σ 0).val = 0 ∨ (σ 0).val = 1
        omega
      have h1 : σ 1 = 0 ∨ σ 1 = 1 := by
        rw [Fin.ext_iff, Fin.ext_iff]
        change (σ 1).val = 0 ∨ (σ 1).val = 1
        omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
    cases x
    · simp only [wordSections, hws, letterSec, List.nil_append,
        List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
        List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
        List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d)]
      exact ih
    · rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [wordSections, hws, h0, h1, letterSec, List.cons_append,
          List.nil_append, List.length_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d)]
        omega
      · simp only [wordSections, hws, h0, h1, letterSec, List.cons_append,
          List.nil_append, List.length_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d)]
        omega
    · rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [wordSections, hws, h0, h1, letterSec, List.cons_append,
          List.nil_append, List.length_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c)]
        omega
      · simp only [wordSections, hws, h0, h1, letterSec, List.cons_append,
          List.nil_append, List.length_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c)]
        omega
    · rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [wordSections, hws, h0, h1, letterSec, List.cons_append,
          List.nil_append, List.length_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d)]
        omega
      · simp only [wordSections, hws, h0, h1, letterSec, List.cons_append,
          List.nil_append, List.length_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d)]
        omega

private theorem count_a_eq_of_isAlternating :
    ∀ w : List GrigorchukLetter, IsAlternating w →
      w.count .b + w.count .c + w.count .d ≤ w.count .a + 1 ∧
      (w.head? = some .a → w.count .b + w.count .c + w.count .d ≤ w.count .a) := by
  intro w hw
  induction w with
  | nil => simp
  | cons x w ih =>
    have ih' := ih (isAlternating_tail hw)
    cases x
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
        List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
        List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d), List.head?_cons]
      cases w with
      | nil => simp
      | cons y rest =>
        have hy : y ≠ .a := hw.1
        have hy_head : (y :: rest).head? ≠ some .a := by
          simp only [List.head?_cons, ne_eq, Option.some.injEq]; exact hy
        have h1 := ih'.1
        cases y <;> simp_all <;> omega
    · cases w with
      | nil => simp
      | cons y rest =>
        rcases hw with ⟨rfl, hrest⟩
        have h2 := ih'.2 rfl
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .a),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
          List.head?_cons] at h2 ⊢
        refine ⟨by omega, fun h ↦ by cases h⟩
    · cases w with
      | nil => simp
      | cons y rest =>
        rcases hw with ⟨rfl, hrest⟩
        have h2 := ih'.2 rfl
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .a),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
          List.head?_cons] at h2 ⊢
        refine ⟨by omega, fun h ↦ by cases h⟩
    · cases w with
      | nil => simp
      | cons y rest =>
        rcases hw with ⟨rfl, hrest⟩
        have h2 := ih'.2 rfl
        simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .a),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
          List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
          List.head?_cons] at h2 ⊢
        refine ⟨by omega, fun h ↦ by cases h⟩

private theorem count_non_a_le_of_isAlternating {w : List GrigorchukLetter}
    (hw : IsAlternating w) :
    w.count .b + w.count .c + w.count .d ≤ (w.length + 1) / 2 := by
  have h1 := (count_a_eq_of_isAlternating w hw).1
  have h2 := count_non_a_eq w
  omega

private theorem isAlternating_opposite_ends_aux :
    ∀ n : ℕ, ∀ w : List GrigorchukLetter, w.length = n → IsAlternating w →
      ∀ x y : GrigorchukLetter, ∀ m : List GrigorchukLetter, w = x :: m ++ [y] →
      ((x = .a ∧ y ≠ .a) ∨ (x ≠ .a ∧ y = .a)) →
      w.count .b + w.count .c + w.count .d = w.count .a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hw x y m hwm hxy
    subst hn
    cases m with
    | nil =>
      rw [hwm]
      rcases hxy with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
      · cases y <;> simp at hy ⊢
      · cases x <;> simp at hx ⊢
    | cons z rest =>
      rw [hwm] at hw
      have h_pair :
          (z ≠ .a ∧ (x = .a ∧ y ≠ .a)) ∨ (z = .a ∧ (x ≠ .a ∧ y = .a)) := by
        rcases hxy with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
        · exact Or.inl ⟨hw.1, rfl, hy⟩
        · refine Or.inr ⟨?_, hx, rfl⟩
          cases x
          · exact absurd rfl hx
          all_goals exact hw.1
      cases rest with
      | nil =>
        rcases h_pair with ⟨hz, rfl, hy⟩ | ⟨rfl, hx, rfl⟩
        · have hy' : y = .a := by
            cases z
            · exact absurd rfl hz
            all_goals exact hw.2.1
          exact absurd hy' hy
        · cases x
          · exact absurd rfl hx
          all_goals exact absurd rfl hw.2.1
      | cons t rest' =>
        have hw_sub : IsAlternating (t :: rest' ++ [y]) :=
          isAlternating_tail (isAlternating_tail hw)
        have hlen_sub : (t :: rest' ++ [y]).length < w.length := by
          rw [hwm]; simp
        have hsub : (t :: rest' ++ [y]).count .b + (t :: rest' ++ [y]).count .c +
            (t :: rest' ++ [y]).count .d = (t :: rest' ++ [y]).count .a := by
          refine ih _ hlen_sub (t :: rest' ++ [y]) rfl hw_sub t y rest' rfl ?_
          rcases h_pair with ⟨hz, rfl, hy⟩ | ⟨rfl, hx, rfl⟩
          · left
            refine ⟨?_, hy⟩
            cases z
            · exact absurd rfl hz
            all_goals exact hw.2.1
          · right
            refine ⟨?_, rfl⟩
            cases x
            · exact absurd rfl hx
            all_goals exact hw.2.1
        rw [hwm]
        rcases h_pair with ⟨hz, rfl, hy⟩ | ⟨rfl, hx, rfl⟩
        · cases z <;> simp at hz <;>
            simp only [List.cons_append, List.count_cons_self,
              List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
              List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
              List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
              List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .a),
              List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
              List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d),
              List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .a),
              List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
              List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d),
              List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .a),
              List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
              List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c)] at hsub ⊢ <;>
            omega
        · cases x <;> simp at hx <;>
            simp only [List.cons_append, List.count_cons_self,
              List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .b),
              List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .c),
              List.count_cons_of_ne (by decide : GrigorchukLetter.a ≠ .d),
              List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .a),
              List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .c),
              List.count_cons_of_ne (by decide : GrigorchukLetter.b ≠ .d),
              List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .a),
              List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .b),
              List.count_cons_of_ne (by decide : GrigorchukLetter.c ≠ .d),
              List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .a),
              List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .b),
              List.count_cons_of_ne (by decide : GrigorchukLetter.d ≠ .c)] at hsub ⊢ <;>
            omega

private theorem word_sq_pow_two_of_sections {g : TreeAut (Fin 2)}
    (hperm : g.firstLevelPerm = 1)
    {k₀ k₁ : ℕ} (hk₀ : (g.restrictLetter 0) ^ 2 ^ k₀ = 1)
    (hk₁ : (g.restrictLetter 1) ^ 2 ^ k₁ = 1) :
    g ^ 2 ^ max k₀ k₁ = 1 := by
  have hpow : ∀ (h : TreeAut (Fin 2)) (m : ℕ),
      h.firstLevelPerm = 1 →
      (h ^ m).firstLevelPerm = 1 ∧
      (h ^ m).restrictLetter 0 = (h.restrictLetter 0) ^ m ∧
      (h ^ m).restrictLetter 1 = (h.restrictLetter 1) ^ m := by
    intro h m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', firstLevelPerm_mul, hm, ih.1, one_mul]
      refine ⟨rfl, ?_, ?_⟩ <;> simp [restrictLetter_mul, ih.1, ih.2, pow_succ']
  obtain ⟨hp, hs0, hs1⟩ := hpow g (2 ^ max k₀ k₁) hperm
  refine treeAut_ext_firstLevel (by simp [hp]) fun x ↦ ?_
  have h0 : (g.restrictLetter 0) ^ 2 ^ max k₀ k₁ = 1 := by
    obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 2 (le_max_left k₀ k₁)
    rw [hm, pow_mul, hk₀, one_pow]
  have h1 : (g.restrictLetter 1) ^ 2 ^ max k₀ k₁ = 1 := by
    obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 2 (le_max_right k₀ k₁)
    rw [hm, pow_mul, hk₁, one_pow]
  fin_cases x <;> simp [hs0, hs1, h0, h1]

private theorem isAlternating_prefix {u v : List GrigorchukLetter}
    (h : IsAlternating (u ++ v)) : IsAlternating u := by
  induction u with
  | nil => simp [IsAlternating]
  | cons x u ih =>
    cases u with
    | nil => simp [IsAlternating]
    | cons y r =>
      cases x <;> exact ⟨h.1, ih h.2⟩

private theorem list_eq_append_singleton {α : Type*} :
    ∀ {l : List α}, l ≠ [] → ∃ m y, l = m ++ [y]
  | [], hl => absurd rfl hl
  | [y], _ => ⟨[], y, rfl⟩
  | x :: z :: r, _ =>
    let ⟨m, y, hm⟩ := list_eq_append_singleton (l := z :: r) (by simp)
    ⟨x :: m, y, by rw [hm]; rfl⟩

private theorem consReduce_eq_cons_of_length {x : GrigorchukLetter} {w : List GrigorchukLetter}
    (h : (consReduce x w).length = w.length + 1) : consReduce x w = x :: w := by
  cases w with
  | nil => rfl
  | cons y rest =>
    by_cases hxy : x = y
    · subst hxy; simp [consReduce] at h; omega
    · cases x <;> cases y
      all_goals try exact absurd rfl hxy
      all_goals simp [consReduce, hxy] at h ⊢

private theorem reduceWord_eq_self_of_length {w : List GrigorchukLetter}
    (h : (reduceWord w).length = w.length) : reduceWord w = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h1 := consReduce_length_le x (reduceWord w)
    have h2 := reduceWord_length_le w
    change (consReduce x (reduceWord w)).length = w.length + 1 at h
    have hlen_w : (reduceWord w).length = w.length := by omega
    have hw_eq : reduceWord w = w := ih hlen_w
    change consReduce x (reduceWord w) = x :: w
    rw [hw_eq]
    rw [hw_eq] at h
    exact consReduce_eq_cons_of_length h

private theorem consReduce_non_a_cons {u v : GrigorchukLetter}
    (hu : u ≠ .a) (hv : v ≠ .a) (r : List GrigorchukLetter) :
    consReduce u (v :: r) = r ∨
      ∃ w : GrigorchukLetter, w ≠ .a ∧ consReduce u (v :: r) = w :: r := by
  cases u <;> cases v
  all_goals try exact absurd rfl hu
  all_goals try exact absurd rfl hv
  · exact Or.inl rfl
  · exact Or.inr ⟨.d, by decide, rfl⟩
  · exact Or.inr ⟨.c, by decide, rfl⟩
  · exact Or.inr ⟨.d, by decide, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨.b, by decide, rfl⟩
  · exact Or.inr ⟨.c, by decide, rfl⟩
  · exact Or.inr ⟨.b, by decide, rfl⟩
  · exact Or.inl rfl

private theorem consReduce_consReduce_length_le {x y : GrigorchukLetter}
    (hx : x ≠ .a) (hy : y ≠ .a) (l : List GrigorchukLetter) :
    (consReduce y (consReduce x l)).length ≤ l.length + 1 := by
  have hlen : ∀ {u v : GrigorchukLetter} {r : List GrigorchukLetter},
      u ≠ .a → v ≠ .a → (consReduce u (v :: r)).length ≤ r.length + 1 := by
    intro u v r hu hv
    rcases consReduce_non_a_cons hu hv r with h | ⟨w, _, h⟩ <;> rw [h] <;> simp
  cases l with
  | nil => exact hlen hy hx
  | cons z r =>
    cases z with
    | a =>
      have hxa : consReduce x (.a :: r) = x :: .a :: r := by
        cases x
        · exact absurd rfl hx
        all_goals rfl
      rw [hxa]
      exact hlen hy hx
    | b =>
      rcases consReduce_non_a_cons hx (by decide : GrigorchukLetter.b ≠ .a) r with
        h | ⟨w, hw, h⟩
      · rw [h]; exact (consReduce_length_le y r).trans (by simp)
      · rw [h]; exact (hlen hy hw).trans (by simp)
    | c =>
      rcases consReduce_non_a_cons hx (by decide : GrigorchukLetter.c ≠ .a) r with
        h | ⟨w, hw, h⟩
      · rw [h]; exact (consReduce_length_le y r).trans (by simp)
      · rw [h]; exact (hlen hy hw).trans (by simp)
    | d =>
      rcases consReduce_non_a_cons hx (by decide : GrigorchukLetter.d ≠ .a) r with
        h | ⟨w, hw, h⟩
      · rw [h]; exact (consReduce_length_le y r).trans (by simp)
      · rw [h]; exact (hlen hy hw).trans (by simp)

private theorem evalLetter_inv (x : GrigorchukLetter) :
    (evalLetter x)⁻¹ = evalLetter x := by
  cases x <;> simp [evalLetter]

private theorem conj_pow_eq_one (a g : TreeAut (Fin 2)) {n : ℕ} (h : g ^ n = 1) :
    (a * g * a⁻¹) ^ n = 1 := by
  simp [conj_pow, h]

private theorem list_eq_cons_append_singleton {α : Type*} :
    ∀ {l : List α}, 2 ≤ l.length → ∃ x m y, l = x :: m ++ [y]
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: r, _ =>
    let ⟨m, z, hm⟩ := list_eq_append_singleton (l := y :: r) (by simp)
    ⟨x, m, z, by rw [hm]; rfl⟩

private theorem exists_pow_two_eq_one_aux :
    ∀ n : ℕ, ∀ r : ℕ, ∀ w : List GrigorchukLetter,
      w.length = n → wordRank w = r → IsAlternating w →
      ∃ k : ℕ, (evalWord w) ^ 2 ^ k = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_len =>
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih_rank =>
      intro w hn hr hw
      subst hn hr
      by_cases hlen0 : w.length = 0
      · obtain rfl : w = [] := List.length_eq_zero_iff.mp hlen0
        exact ⟨0, by simp⟩
      by_cases hlen1 : w.length = 1
      · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
        refine ⟨1, ?_⟩
        cases x <;> simp [evalLetter]
      have hw_ge2 : 2 ≤ w.length := by omega
      rcases hws : wordSections w with ⟨σ, s0, s1⟩
      obtain ⟨hperm, hs0, hs1⟩ := wordSections_spec w
      rw [hws] at hperm hs0 hs1
      have hcounts := wordSections_counts w
      rw [hws] at hcounts
      dsimp only at hperm hs0 hs1 hcounts
      have hna := count_non_a_le_of_isAlternating hw
      have hperm_eq := wordSections_perm w
      rw [hws] at hperm_eq
      dsimp only at hperm_eq
      by_cases hpar : w.count .a % 2 = 0
      · simp only [hpar, ↓reduceIte] at hperm_eq
        have hperm1 : (evalWord w).firstLevelPerm = 1 := hperm.trans hperm_eq
        have hrs0_lt : (reduceWord s0).length < w.length :=
          (reduceWord_length_le s0).trans_lt (by omega)
        have hrs1_lt : (reduceWord s1).length < w.length :=
          (reduceWord_length_le s1).trans_lt (by omega)
        obtain ⟨k₀, hk₀⟩ := ih_len (reduceWord s0).length hrs0_lt
          (wordRank (reduceWord s0)) (reduceWord s0) rfl rfl (isAlternating_reduceWord s0)
        obtain ⟨k₁, hk₁⟩ := ih_len (reduceWord s1).length hrs1_lt
          (wordRank (reduceWord s1)) (reduceWord s1) rfl rfl (isAlternating_reduceWord s1)
        rw [evalWord_reduceWord, ← hs0] at hk₀
        rw [evalWord_reduceWord, ← hs1] at hk₁
        exact ⟨max k₀ k₁, word_sq_pow_two_of_sections hperm1 hk₀ hk₁⟩
      · simp only [hpar, ↓reduceIte] at hperm_eq
        have hperm_swap : (evalWord w).firstLevelPerm = Equiv.swap 0 1 :=
          hperm.trans hperm_eq
        obtain ⟨x, m, y, hwm⟩ := list_eq_cons_append_singleton hw_ge2
        have hw_alt : IsAlternating (x :: m ++ [y]) := hwm ▸ hw
        have hm_alt : IsAlternating m :=
          isAlternating_prefix (isAlternating_tail hw_alt)
        have h_opp_case :
            ((x = .a ∧ y ≠ .a) ∨ (x ≠ .a ∧ y = .a)) →
            ∃ k : ℕ, (evalWord w) ^ 2 ^ k = 1 := by
          intro h_opp
          have h_eq_a := isAlternating_opposite_ends_aux w.length w rfl hw x y m hwm h_opp
          have h_non_a := count_non_a_eq w
          have h_half : 2 * (w.count .b + w.count .c + w.count .d) = w.length := by omega
          have hg2_perm : ((evalWord w) ^ 2).firstLevelPerm = 1 := by
            rw [sq, firstLevelPerm_mul, hperm_swap]
            ext i; fin_cases i <;> simp
          have hg2_s0 : ((evalWord w) ^ 2).restrictLetter 0 = evalWord (s1 ++ s0) := by
            rw [sq, restrictLetter_mul, hperm_swap, Equiv.swap_apply_left, hs0, hs1,
              evalWord_append]
          have hg2_s1 : ((evalWord w) ^ 2).restrictLetter 1 = evalWord (s0 ++ s1) := by
            rw [sq, restrictLetter_mul, hperm_swap, Equiv.swap_apply_right, hs0, hs1,
              evalWord_append]
          have h_sub_order : ∀ u : List GrigorchukLetter,
              u.length = s0.length + s1.length →
              u.count .d = w.count .c →
              u.count .c = w.count .b →
              ∃ k : ℕ, (evalWord u) ^ 2 ^ k = 1 := by
            intro u hu_len hud huc
            let ru := reduceWord u
            have hru_le : ru.length ≤ u.length := reduceWord_length_le u
            have hu_le : u.length ≤ w.length - w.count .d := by omega
            by_cases hlt : ru.length < w.length
            · obtain ⟨k, hk⟩ := ih_len ru.length hlt (wordRank ru) ru rfl rfl
                (isAlternating_reduceWord u)
              rw [evalWord_reduceWord] at hk
              exact ⟨k, hk⟩
            · have hru_eq_u : ru.length = u.length := by omega
              have hu_eq_w : u.length = w.length := by omega
              have hd0 : w.count .d = 0 := by omega
              have hru_self : ru = u := reduceWord_eq_self_of_length hru_eq_u
              have hnd : .d ∉ w := mt mem_iff_count_pos.mp (by omega)
              have hrank_lt : wordRank ru < wordRank w := by
                by_cases hc : .c ∈ w
                · have hc_pos : 0 < w.count .c := mem_iff_count_pos.mp hc
                  have hd_ru : .d ∈ ru := mem_iff_count_pos.mpr (by rw [hru_self, hud]; omega)
                  simp [wordRank, hnd, hc, hd_ru]
                · have hc0 : w.count .c = 0 := by
                    by_contra hc_ne
                    exact hc (mem_iff_count_pos.mpr (by omega))
                  have hb_pos : 0 < w.count .b := by omega
                  have hc_ru : .c ∈ ru := mem_iff_count_pos.mpr (by rw [hru_self, huc]; omega)
                  have hru_lt2 : wordRank ru ≤ 1 := by
                    dsimp only [wordRank]
                    split_ifs <;> omega
                  have hrw : wordRank w = 2 := by simp [wordRank, hnd, hc]
                  omega
              obtain ⟨k, hk⟩ := ih_rank (wordRank ru) hrank_lt ru (hru_eq_u.trans hu_eq_w)
                rfl (isAlternating_reduceWord u)
              rw [evalWord_reduceWord] at hk
              exact ⟨k, hk⟩
          obtain ⟨k₀, hk₀⟩ := h_sub_order (s1 ++ s0) (by simp; omega)
            (by simp [List.count_append]; omega) (by simp [List.count_append]; omega)
          obtain ⟨k₁, hk₁⟩ := h_sub_order (s0 ++ s1) (by simp)
            (by simp [List.count_append]; omega) (by simp [List.count_append]; omega)
          rw [← hg2_s0] at hk₀
          rw [← hg2_s1] at hk₁
          refine ⟨max k₀ k₁ + 1, ?_⟩
          rw [pow_succ', pow_mul]
          exact word_sq_pow_two_of_sections hg2_perm hk₀ hk₁
        by_cases hx : x = .a <;> by_cases hy : y = .a
        · subst hx hy
          have hm_lt : m.length < w.length := by rw [hwm]; simp
          obtain ⟨k, hk⟩ := ih_len m.length hm_lt (wordRank m) m rfl rfl hm_alt
          refine ⟨k, ?_⟩
          have hw_conj : evalWord w =
              evalLetter .a * evalWord m * (evalLetter .a)⁻¹ := by
            rw [hwm]
            change evalWord (GrigorchukLetter.a :: (m ++ [GrigorchukLetter.a])) = _
            rw [evalWord_cons, evalWord_append, evalWord_cons, evalWord_nil, mul_one,
              evalLetter_inv, mul_assoc]
          rw [hw_conj]
          exact conj_pow_eq_one (evalLetter .a) (evalWord m) hk
        · exact h_opp_case (Or.inl ⟨hx, hy⟩)
        · exact h_opp_case (Or.inr ⟨hx, hy⟩)
        · let w' := reduceWord (y :: x :: m)
          have hw'_len : w'.length < w.length := by
            have h1 := consReduce_consReduce_length_le hx hy (reduceWord m)
            have h2 := reduceWord_length_le m
            have hw_len : w.length = m.length + 2 := by rw [hwm]; simp
            change (consReduce y (consReduce x (reduceWord m))).length < w.length
            omega
          obtain ⟨k, hk⟩ := ih_len w'.length hw'_len (wordRank w') w' rfl rfl
            (isAlternating_reduceWord (y :: x :: m))
          rw [evalWord_reduceWord] at hk
          refine ⟨k, ?_⟩
          have hy_sq : evalLetter y * evalLetter y = 1 := by
            cases y <;> simp [evalLetter, ← sq]
          have hw_conj : evalWord w =
              evalLetter y * evalWord (y :: x :: m) * (evalLetter y)⁻¹ := by
            rw [hwm]
            change evalWord (x :: (m ++ [y])) = _
            rw [evalWord_cons, evalWord_append, evalWord_cons, evalWord_nil, mul_one,
              evalWord_cons, evalWord_cons, evalLetter_inv]
            calc
              evalLetter x * evalWord m * evalLetter y =
                  1 * (evalLetter x * evalWord m) * evalLetter y := by rw [one_mul]
              _ = (evalLetter y * evalLetter y) * (evalLetter x * evalWord m) * evalLetter y := by
                  rw [hy_sq]
              _ = evalLetter y * (evalLetter y * (evalLetter x * evalWord m)) * evalLetter y := by
                  simp only [mul_assoc]
          rw [hw_conj]
          exact conj_pow_eq_one (evalLetter y) (evalWord (y :: x :: m)) hk

/-- Every element of the First Grigorchuk group has order a power of $2$. -/
theorem isPGroup_two_grigorchukGroup : IsPGroup 2 grigorchukGroup := by
  intro ⟨g, hg⟩
  obtain ⟨w, rfl⟩ := exists_evalWord_eq hg
  let rw := reduceWord w
  obtain ⟨k, hk⟩ := exists_pow_two_eq_one_aux rw.length (wordRank rw) rw rfl rfl
    (isAlternating_reduceWord w)
  rw [evalWord_reduceWord] at hk
  exact ⟨k, Subtype.ext hk⟩

/-- The First Grigorchuk group is a torsion group (every element has finite order). -/
theorem isMulTorsion_grigorchukGroup : IsMulTorsion grigorchukGroup := fun g ↦ by
  obtain ⟨k, hk⟩ := isPGroup_two_grigorchukGroup g
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ k, pow_pos (by decide) k, hk⟩

end GrigorchukTorsion

end Fin2

end TreeAut


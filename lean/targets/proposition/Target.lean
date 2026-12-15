import Mathlib

/-- Test for a three-entry pattern with the specified adjacency requirements. -/
def zhaoHasTriple (adjacentFirst adjacentLast : Bool)
    (orderTest : Nat → Nat → Nat → Bool) (entries : List Nat) : Bool :=
  let indexed := entries.zip (List.range entries.length)
  indexed.any fun (a, i) =>
    indexed.any fun (b, j) =>
      indexed.any fun (c, k) =>
        decide (i < j ∧ j < k) &&
          (!adjacentFirst || decide (i + 1 = j)) &&
          (!adjacentLast || decide (j + 1 = k)) && orderTest a b c

def zhaoOrder123 (a b c : Nat) : Bool := decide (a < b ∧ b < c)

def zhaoOrder231 (a b c : Nat) : Bool := decide (c < a ∧ a < b)

/-- The first stack avoids 1-23 and 23-1 simultaneously, read from top to bottom. -/
def zhaoForbiddenStack (stack : List Nat) : Bool :=
  zhaoHasTriple false true zhaoOrder123 stack ||
    zhaoHasTriple true false zhaoOrder231 stack

/-- Push the waiting entry as soon as possible, returning any entries popped first. -/
def zhaoPush (waiting : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [waiting])
  | top :: rest =>
      if zhaoForbiddenStack (waiting :: top :: rest) then
        let (popped, stack) := zhaoPush waiting rest
        (top :: popped, stack)
      else
        ([], waiting :: top :: rest)

/-- Process the unread entries from left to right and drain the stack at the conclusion. -/
def zhaoRightGreedyStack : List Nat → List Nat → List Nat
  | [], stack => stack
  | waiting :: unread, stack =>
      let (popped, nextStack) := zhaoPush waiting stack
      popped ++ zhaoRightGreedyStack unread nextStack

/-- The sorting class consists of inputs whose output avoids classical 231. -/
def zhaoTableFourSortingClass (n : Nat) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π =>
    let input := (List.finRange n).map fun i => (π i).val
    zhaoHasTriple false false zhaoOrder231 (zhaoRightGreedyStack input []) = false

/-- William Zhao, arXiv:2410.17057v1, Section 5, Table 4, A000984 row. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 1 ≤ n → (zhaoTableFourSortingClass n).card = Nat.choose (2 * n - 2) (n - 1)

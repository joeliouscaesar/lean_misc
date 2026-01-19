-- shows reverse reverse is the same as the identity function on lists
-- reverse_splits is an important intermediate step to be able to apply the ih
def reverse_list : List α → List α
| [] => []
| x::xs => (reverse_list xs) ++ [x]

theorem reverse_splits : reverse_list (xs ++ ys) = (reverse_list ys) ++ (reverse_list xs) := by
  induction xs with
  | nil => (
    rw [reverse_list]
    rw [List.nil_append, List.append_nil]
  )
  | cons a as ih => (
    -- reverse_list (as ++ ys) ++ [a] by refl is reverse_list (a::as + ys)
    let step0 : reverse_list (a :: as ++ ys) = reverse_list (as ++ ys) ++ [a] := by rfl
    let step1 : reverse_list (as ++ ys) ++ [a] = reverse_list ys ++ reverse_list as ++ [a] := by rw[ih]
    -- intermediate step
    let step1_5 : reverse_list as ++ [a] = reverse_list (a::as) := by rfl
    let step2 : reverse_list ys ++ reverse_list as ++ [a] = reverse_list ys ++ (reverse_list as ++ [a]) := by apply List.append_assoc
    let step3 : reverse_list ys ++ (reverse_list as ++ [a]) = reverse_list ys ++ reverse_list (a::as) := by rw [step1_5]
    rw [step0, step1, step2, step3]
  )

theorem reverse_reverse {α: Type} (xs:List α) : reverse_list (reverse_list xs) = xs := by
  induction xs with
  | nil => (
    rw [reverse_list, reverse_list]
  )
  | cons a as ih => (
    rw [reverse_list, reverse_splits, ih, reverse_list, reverse_list, List.nil_append]
    rfl
  )














  
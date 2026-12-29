import Laws

/-!
What `Laws.lean` must prove about the functions that `import_julia "trees.jl"` defines.
These statements are the definition of done: change `Laws.lean`, never this file.
-/

-- What each function computes
example : ∀ t : Tree, t.count < 2 ^ 63 → (nodes t).toInt = t.count := nodes_eq
example : ∀ t : Tree, t.count < 2 ^ 63 → (depth t).toInt = t.height := depth_eq
example : ∀ t : Tree, t.count < 2 ^ 63 → (constants t).toInt = t.constantCount := constants_eq

-- Laws for every tree
example : ∀ t : Tree, t.count < 2 ^ 63 → depth t ≤ nodes t := depth_le_nodes
example : ∀ t : Tree, t.count < 2 ^ 63 → constants t ≤ nodes t := constants_le_nodes
example : ∀ t : Tree, t.count < 2 ^ 63 → (hasconst t = true ↔ constants t ≠ 0) := hasconst_iff
example : ∀ t : Tree, t.count < 2 ^ 63 → (hasops t = false ↔ nodes t = 1) := hasops_iff

-- A law that is false, refuted by a tree
example : ¬∀ t : Tree, same t t = true := not_same_self

-- Constants compare as Julia's numbers do
example : same (.constant 0.0) (.constant (-0.0)) = true := same_zeros
example : ∀ i j : UInt16, same (.variable i) (.variable j) = (i == j) := same_variables

-- The readable functions show their recursion
example (o : UInt8) (l r : Tree) : nodes (.binary o l r) = 1 + nodes l + nodes r := rfl
example (o : UInt8) (l : Tree) : constants (.unary o l) = constants l := rfl

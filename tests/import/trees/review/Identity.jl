same_object(s::Tree, t::Tree) = s === t
identity_self(t::Tree) = t === t
negative_constant(t::Tree) = t.degree == 0 && t.constant && signbit(t.val)
same_constant_value(s::Tree, t::Tree) =
    s.degree == 0 && s.constant && t.degree == 0 && t.constant && isequal(s.val, t.val)

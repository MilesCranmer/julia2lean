function review_nodes_div(t::Tree, d::Int64)::Int64
    return div(review_count(t), d)
end

function review_count(t::Tree)::Int64
    if t.degree == 0
        return 1
    elseif t.degree == 1
        return 1 + review_count(t.children[1].x)
    else
        return 1 + review_count(t.children[1].x) + review_count(t.children[2].x)
    end
end

review_constant(t::Tree) = DynamicExpressions.NodeUtilsModule.is_constant(t)

using DynamicExpressions
const Tree = Node{Float64,2}

leaf_feature(i::UInt16) = Tree(; feature=i).feature
leaf_value(x::Float64) = Tree(; val=x).val

function copied_feature(i::UInt16, j::UInt16)
    source = Tree()
    source.degree = 0x00
    source.constant = false
    source.feature = i
    dest = Tree()
    set_node!(dest, source)
    source.feature = j
    return dest.feature
end

function copied_payload(constant::Bool, x::UInt16)
    source = Node{UInt16,2}()
    source.degree = 0x00
    source.constant = constant
    if constant
        source.val = x
    else
        source.feature = x
    end
    dest = Node{UInt16,2}()
    set_node!(dest, source)
    return dest.constant ? dest.val : dest.feature
end

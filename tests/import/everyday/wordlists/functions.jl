struct Item
    name::String
    count::Int
end

function words_over(words::Vector{String}, n::Int)
    out = String[]
    for w in words
        if ncodeunits(w) > n
            push!(out, w)
        end
    end
    return out
end

function replace_first!(words::Vector{String}, old::String, new::String)
    for i in eachindex(words)
        if words[i] == old
            words[i] = new
            return true
        end
    end
    return false
end

function count_over(words::Vector{String}, n::Int)
    k = 0
    for w in words
        k += ncodeunits(w) > n
    end
    return k
end
count_rest(words::Vector{String}, n::Int) = length(words) - count_over(words, n)

function in_stock(items::Vector{Item})
    out = String[]
    for x in items
        x.count > 0 && push!(out, x.name)
    end
    return out
end

function restock!(items::Vector{Item}, name::String, n::Int)
    for i in eachindex(items)
        if items[i].name == name
            items[i] = Item(name, items[i].count + n)
        end
    end
    return items
end

function without_drafts(tags::Vector{Symbol})
    out = Symbol[]
    for t in tags
        t === :draft || push!(out, t)
    end
    return out
end

function answered(answers::Vector{Union{Nothing,String}})
    n = 0
    for a in answers
        n += a !== nothing
    end
    return n
end

function bytes_in(m::Memory{String})
    n = 0
    for w in m
        n += ncodeunits(w)
    end
    return n
end

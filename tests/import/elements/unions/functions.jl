maybe_first(v::Vector{Union{Nothing,Int}}) = isempty(v) ? nothing : v[1]
word_first(v::Vector{Union{Nothing,String}}) = isempty(v) ? nothing : v[1]
reading(v::Vector{Union{Missing,Float64}}, i::Int) = v[i]
replace_reading!(v::Vector{Union{Missing,Float64}}, i::Int, x::Float64) = (v[i] = x; nothing)
function nmissing(v::Vector{Union{Missing,Float64}})
    n = 0
    for x in v
        n += x === missing
    end
    n
end
absences(v::Vector{Union{Missing,Float64}}) = [x === missing for x in v]
mem_first(v::Memory{Union{Nothing,Int}}) = isempty(v) ? nothing : v[1]

struct Sample
    reading::Union{Missing,Float64}
end
sample_reading(s::Sample) = s.reading

struct Label
    word::Union{Nothing,String}
end
label_at(v::Vector{Label}, i::Int) = v[i].word

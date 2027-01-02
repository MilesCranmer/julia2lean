first_pair(v::Vector{Tuple{Int,String}}) = isempty(v) ? 0 : v[1][1]
add_tuple!(v::Vector{Tuple{Int,String}}, x::Tuple{Int,String}) = push!(v, x)
add_string!(v::Vector{String}, x::String) = push!(v, x)
label_all(v::Vector{String}) = [(i, s) for (i, s) in enumerate(v)]
first_slot(v::Memory{Tuple{Int,String}}) = isempty(v) ? 0 : v[1][1]

const Row = @NamedTuple{x::Int,y::Bool}
first_row(v::Vector{Row}) = isempty(v) ? 0 : v[1].x
put_row!(v::Vector{Row}, i::Int, x::Row) = (v[i] = x; nothing)
add_row!(v::Vector{Row}, x::Row) = push!(v, x)
function sum_rows(v::Vector{Row})
    n = 0
    for row in v
        row.y && (n += row.x)
    end
    n
end
row_values(v::Vector{Row}) = [row.x for row in v]

first_key(v::Vector{Pair{Int,String}}) = isempty(v) ? 0 : v[1].first
put_entry!(v::Vector{Pair{Int,String}}, i::Int, x::Pair{Int,String}) = (v[i] = x; nothing)
add_entry!(v::Vector{Pair{Int,String}}, x::Pair{Int,String}) = push!(v, x)
function sum_keys(v::Vector{Pair{Int,String}})
    n = 0
    for p in v
        n += p.first
    end
    n
end
entry_values(v::Vector{Pair{Int,String}}) = [p.second for p in v]

@enum Signal::Int8 stop=-2 go=6
first_signal(v::Vector{Signal}) = isempty(v) ? stop : v[1]
put_signal!(v::Vector{Signal}, i::Int, x::Signal) = (v[i] = x; nothing)
add_signal!(v::Vector{Signal}, x::Signal) = push!(v, x)
function count_go(v::Vector{Signal})
    n = 0
    for signal in v
        signal === go && (n += 1)
    end
    n
end
copy_signals(v::Vector{Signal}) = [s for s in v]

first_char(v::Vector{Char}) = isempty(v) ? 'x' : v[1]
add_char!(v::Vector{Char}, x::Char) = push!(v, x)

struct Marker end
struct Label
    item::Tuple{Marker,Pair{Int,Signal}}
end
label_signal(v::Vector{Label}) = isempty(v) ? stop : v[1].item[2].second
add_label!(v::Vector{Label}, x::Label) = push!(v, x)

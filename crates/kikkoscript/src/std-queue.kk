;;;; Pure zero-`mut` persistent O(1) amortized FIFO queue (`std.queue`).
;;;;
;;;; Import with `use std.queue.{..}` or
;;;; `use std.queue.{ Queue, empty, singleton, from-list, to-list, is-empty, count, peek, push, push-all, pop, filter }`.
;;;; Lazily loaded when a script references `std.queue` (and shared internally
;;;; by `std.concurrency`).
;;;;
;;;; Backed by two `ListSlice` buffers (`front` and `back`) inside a sealed
;;;; `opaque record Queue[a]`: pushing appends in O(1) FBIP to `back` when
;;;; uniquely owned, popping advances `front` in O(1) (swapping `back` into
;;;; `front` with zero reversal when `front` empties), and `impl Eq` compares
;;;; queues by canonical FIFO element order regardless of internal split.

std = module do
    @pub { queue }
    queue = module do
        @pub {
            Queue,
            empty, singleton, from-list, to-list,
            q-is-empty as is-empty, q-count as count,
            peek, push, push-all, pop, q-filter as filter,
        }

        ;;; Sealed persistent O(1) amortized two-slice FIFO queue.
        opaque record Queue[a] = {
            front :: List[a],
            back :: List[a],
            len :: Int,
        }

        empty-queue = Queue { front = [], back = [], len = 0 }

        ;;; Returns an empty FIFO queue.
        empty :: () -> Queue[a]
        empty = -> empty-queue

        ;;; Returns a FIFO queue containing a single element `item`.
        singleton :: a -> Queue[a]
        singleton = item -> Queue { front = [item], back = [], len = 1 }

        ;;; Constructs a FIFO queue from `xs` in O(1) time preserving list order.
        from-list :: List[a] -> Queue[a]
        from-list = xs -> if list-len xs == 0 do
            empty-queue
        else
            Queue { front = xs, back = [], len = list-len xs }
        end

        ;;; Materializes all elements of `q` as a `List[a]` in FIFO order.
        to-list :: Queue[a] -> List[a]
        to-list = q -> do
            Queue { front, back, .. } = q
            if list-len back == 0 do
                front
            else if list-len front == 0 do
                back
            else
                front ++ back
            end
        end

        ;;; Returns `true` when `q` contains zero elements (O(1)).
        q-is-empty :: Queue[a] -> Bool
        q-is-empty = q -> q.len == 0

        ;;; Returns the number of elements stored in `q` in O(1) time.
        q-count :: Queue[a] -> Int
        q-count = q -> q.len

        ;;; Returns the oldest element at the front of `q` without removing it (O(1)).
        peek :: Queue[a] -> Option[a]
        peek = q -> match q.front do
            | [head, ..] -> Some head
            | [] -> match q.back do
                | [head, ..] -> Some head
                | [] -> None
            end
        end

        ;;; Enqueues `item` at the back of `q` in O(1) amortized time
        ;;; (mutating the backing `back` buffer and record in place when uniquely owned).
        push :: a -> Queue[a] -> Queue[a]
        push = item q -> Queue {
            ..q,
            back = [..q.back, item],
            len = q.len + 1,
        }

        ;;; Enqueues every element of `items` at the back of `q` in list order.
        push-all :: List[a] -> Queue[a] -> Queue[a]
        push-all = items q -> do
            n = list-len items
            if n == 0 do
                q
            else if q.len == 0 do
                Queue {
                    ..q,
                    front = items,
                    back = [],
                    len = n,
                }
            else
                Queue {
                    ..q,
                    back = if list-len q.back == 0 do items else q.back ++ items end,
                    len = q.len + n,
                }
            end
        end

        ;;; Removes and returns the oldest element at the front of `q` together
        ;;; with the remaining queue in O(1) amortized time, or `None` when empty.
        pop :: Queue[a] -> Option[(a, Queue[a])]
        pop = q -> match q.front do
            | [head, ..tail] -> Some (
                head,
                Queue {
                    ..q,
                    front = tail,
                    len = q.len - 1,
                },
            )
            | [] -> match q.back do
                | [head, ..tail] -> Some (
                    head,
                    Queue {
                        ..q,
                        front = tail,
                        back = [],
                        len = q.len - 1,
                    },
                )
                | [] -> None
            end
        end

        ;;; Keeps only elements of `q` satisfying `pred` in FIFO order.
        q-filter :: (a -> Bool can e) -> Queue[a] -> Queue[a] can e
        q-filter = pred q -> do
            Queue { front, back, .. } = q
            kept-front = filter pred front
            kept-back = filter pred back
            total = list-len kept-front + list-len kept-back
            if total == 0 do
                empty-queue
            else
                Queue {
                    front = kept-front,
                    back = kept-back,
                    len = total,
                }
            end
        end

        impl Eq for Queue[a] where Eq[a] do
            eq = a b -> if a.len != b.len do
                false
            else
                to-list a == to-list b
            end
        end

        impl To-String for Queue[a] where To-String[a] do
            to-string = q -> "Queue[" ~ str-join ", " (map to-string (to-list q)) ~ "]"
        end
    end
end

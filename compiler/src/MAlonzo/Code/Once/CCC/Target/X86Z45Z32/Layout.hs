{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Layout where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RuntimeParams
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth
import qualified MAlonzo.Code.Once.Memory.FrameOps
import qualified MAlonzo.Code.Once.Memory.MemoryLayoutSemantics
import qualified MAlonzo.Code.Once.Memory.Regions
import qualified MAlonzo.Code.Once.Memory.RuntimeContract
import qualified MAlonzo.Code.Once.Memory.StackSlots
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.CCC.Target.X86-32.Layout.x86-32-stack-bounds
d_x86'45'32'45'stack'45'bounds_10 ::
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
d_x86'45'32'45'stack'45'bounds_10
  = coe
      MAlonzo.Code.Once.Memory.RuntimeContract.du_stack'45'bounds_54
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RuntimeParams.d_x86'45'32'45'runtime_10)
-- Once.CCC.Target.X86-32.Layout.x86-32-heap-bounds
d_x86'45'32'45'heap'45'bounds_12 ::
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
d_x86'45'32'45'heap'45'bounds_12
  = coe
      MAlonzo.Code.Once.Memory.RuntimeContract.du_heap'45'bounds_56
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RuntimeParams.d_x86'45'32'45'runtime_10)
-- Once.CCC.Target.X86-32.Layout.x86-32-code-bounds
d_x86'45'32'45'code'45'bounds_14 ::
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
d_x86'45'32'45'code'45'bounds_14
  = coe
      MAlonzo.Code.Once.Memory.RuntimeContract.du_code'45'bounds_58
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RuntimeParams.d_x86'45'32'45'runtime_10)
-- Once.CCC.Target.X86-32.Layout.x86-32-layout
d_x86'45'32'45'layout_16 ::
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_MemoryLayout_30
d_x86'45'32'45'layout_16
  = coe
      MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.C_constructor_52
      (coe d_x86'45'32'45'stack'45'bounds_10)
      (coe d_x86'45'32'45'heap'45'bounds_12)
      (coe d_x86'45'32'45'code'45'bounds_14)
      (\ v0 ->
         coe
           MAlonzo.Code.Once.Memory.RuntimeContract.du_intervals'45'disjoint_78)
-- Once.CCC.Target.X86-32.Layout.Regions.InHeap
d_InHeap_20 :: Integer -> ()
d_InHeap_20 = erased
-- Once.CCC.Target.X86-32.Layout.Regions.InStack
d_InStack_22 :: Integer -> ()
d_InStack_22 = erased
-- Once.CCC.Target.X86-32.Layout.Regions.stack-bounds
d_stack'45'bounds_24 ::
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
d_stack'45'bounds_24
  = coe
      MAlonzo.Code.Once.Memory.Regions.d_stack'45'bounds_8
      (coe d_x86'45'32'45'layout_16)
-- Once.CCC.Target.X86-32.Layout.StackSlots._≟SP_
d__'8799'SP__28 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'SP__28
  = coe MAlonzo.Code.Once.Memory.StackSlots.du__'8799'SP__62
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackPointer
d_StackPointer_30 :: ()
d_StackPointer_30 = erased
-- Once.CCC.Target.X86-32.Layout.StackSlots.offset-distinct
d_offset'45'distinct_32 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_offset'45'distinct_32 = erased
-- Once.CCC.Target.X86-32.Layout.StackSlots.slot-addr
d_slot'45'addr_34 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer -> Integer
d_slot'45'addr_34
  = coe
      MAlonzo.Code.Once.Memory.StackSlots.du_slot'45'addr_96
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_x86'45'32'45'stack'45'growth_118)
-- Once.CCC.Target.X86-32.Layout.StackSlots.stack-addr-inj
d_stack'45'addr'45'inj_38 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'addr'45'inj_38 = erased
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackAddr
d_StackAddr_39 = ()
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackAddr.addr
d_addr_42 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 -> Integer
d_addr_42 v0
  = coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v0)
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackAddr.in-stack
d_in'45'stack_44 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_in'45'stack_44 v0
  = coe MAlonzo.Code.Once.Memory.StackSlots.d_in'45'stack_22 (coe v0)
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackGrowth′.grow
d_grow_48 :: Integer -> Integer -> Integer
d_grow_48
  = coe
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_x86'45'32'45'grow_12
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackGrowth′.grow-addr-injective
d_grow'45'addr'45'injective_50 ::
  Integer ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_grow'45'addr'45'injective_50 = erased
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackGrowth′.grow-identity
d_grow'45'identity_52 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_grow'45'identity_52 = erased
-- Once.CCC.Target.X86-32.Layout.StackSlots.StackGrowth′.grow-injective
d_grow'45'injective_54 ::
  Integer ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_grow'45'injective_54 = erased
-- Once.CCC.Target.X86-32.Layout.FrameOps.frameSlot
d_frameSlot_58 ::
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer -> Maybe Integer
d_frameSlot_58
  = coe
      MAlonzo.Code.Once.Memory.FrameOps.du_frameSlot_36
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_x86'45'32'45'stack'45'growth_118)
-- Once.CCC.Target.X86-32.Layout.FrameOps.stackAddr-write-preserves-heap
d_stackAddr'45'write'45'preserves'45'heap_60 ::
  (Integer -> Maybe Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stackAddr'45'write'45'preserves'45'heap_60 = erased
-- Once.CCC.Target.X86-32.Layout.FrameOps.FrameSlotInternal.frameSlot-is-readMem
d_frameSlot'45'is'45'readMem_64 ::
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_frameSlot'45'is'45'readMem_64 = erased
-- Once.CCC.Target.X86-32.Layout.FrameOps.FrameSlotInternal.init-frame-slot-at-base
d_init'45'frame'45'slot'45'at'45'base_66 ::
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_init'45'frame'45'slot'45'at'45'base_66 = erased
-- Once.CCC.Target.X86-32.Layout.x86-32-stack-lower-zero
d_x86'45'32'45'stack'45'lower'45'zero_68 ::
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_x86'45'32'45'stack'45'lower'45'zero_68 = erased
-- Once.CCC.Target.X86-32.Layout.stack-sub-preserves
d_stack'45'sub'45'preserves_74 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stack'45'sub'45'preserves_74 v0 v1 v2 ~v3
  = du_stack'45'sub'45'preserves_74 v0 v1 v2
du_stack'45'sub'45'preserves_74 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stack'45'sub'45'preserves_74 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
             (coe du_a'8760'k'8804'upper_90 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.Layout._.a∸k≤upper
d_a'8760'k'8804'upper_90 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_a'8760'k'8804'upper_90 v0 v1 ~v2 v3 ~v4
  = du_a'8760'k'8804'upper_90 v0 v1 v3
du_a'8760'k'8804'upper_90 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_a'8760'k'8804'upper_90 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe
         MAlonzo.Code.Data.Nat.Properties.d_m'8760'n'8804'm_5184 (coe v0)
         (coe v1))
      (coe v2)
-- Once.CCC.Target.X86-32.Layout.stack-sub-preserves'
d_stack'45'sub'45'preserves''_96 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stack'45'sub'45'preserves''_96 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
             (coe
                MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                (coe
                   MAlonzo.Code.Data.Nat.Properties.d_m'8760'n'8804'm_5184 (coe v0)
                   (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.Layout.slot-addr-≥-base
d_slot'45'addr'45''8805''45'base_110 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'addr'45''8805''45'base_110 v0 ~v1
  = du_slot'45'addr'45''8805''45'base_110 v0
du_slot'45'addr'45''8805''45'base_110 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'addr'45''8805''45'base_110 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_m'8804'm'43'n_3624
      (coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v0))
-- Once.CCC.Target.X86-32.Layout.slot-addr-next-is-base-plus-word
d_slot'45'addr'45'next'45'is'45'base'45'plus'45'word_118 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot'45'addr'45'next'45'is'45'base'45'plus'45'word_118 = erased
-- Once.CCC.Target.X86-32.Layout.frame-below-slot0-disjoint
d_frame'45'below'45'slot0'45'disjoint_128 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_frame'45'below'45'slot0'45'disjoint_128 = erased
-- Once.CCC.Target.X86-32.Layout._.slot0-eq
d_slot0'45'eq_144 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot0'45'eq_144 = erased
-- Once.CCC.Target.X86-32.Layout._.slot-k-≥-frame2
d_slot'45'k'45''8805''45'frame2_146 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'k'45''8805''45'frame2_146 ~v0 v1 ~v2 ~v3 ~v4
  = du_slot'45'k'45''8805''45'frame2_146 v1
du_slot'45'k'45''8805''45'frame2_146 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'k'45''8805''45'frame2_146 v0
  = coe du_slot'45'addr'45''8805''45'base_110 (coe v0)
-- Once.CCC.Target.X86-32.Layout._.slot0<slot-k
d_slot0'60'slot'45'k_148 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot0'60'slot'45'k_148 ~v0 v1 ~v2 v3 ~v4
  = du_slot0'60'slot'45'k_148 v1 v3
du_slot0'60'slot'45'k_148 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot0'60'slot'45'k_148 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
      (coe v1) (coe du_slot'45'k'45''8805''45'frame2_146 (coe v0))
-- Once.CCC.Target.X86-32.Layout._.slot0≡slot-k
d_slot0'8801'slot'45'k_152 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_slot0'8801'slot'45'k_152 = erased
-- Once.CCC.Target.X86-32.Layout.frame-preserved-slot0-disjoint
d_frame'45'preserved'45'slot0'45'disjoint_160 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_frame'45'preserved'45'slot0'45'disjoint_160 = erased
-- Once.CCC.Target.X86-32.Layout._.word-size>0
d_word'45'size'62'0_174 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_word'45'size'62'0_174 ~v0 ~v1 ~v2 ~v3 = du_word'45'size'62'0_174
du_word'45'size'62'0_174 ::
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_word'45'size'62'0_174
  = coe
      MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
      (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
-- Once.CCC.Target.X86-32.Layout._.frame1<frame1+4
d_frame1'60'frame1'43'4_176 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_frame1'60'frame1'43'4_176 v0 ~v1 ~v2 ~v3
  = du_frame1'60'frame1'43'4_176 v0
du_frame1'60'frame1'43'4_176 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_frame1'60'frame1'43'4_176 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_m'60'm'43'n_3736
      (coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v0))
      (coe du_word'45'size'62'0_174)
-- Once.CCC.Target.X86-32.Layout._.frame1<frame2
d_frame1'60'frame2_178 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_frame1'60'frame2_178 v0 ~v1 ~v2 v3
  = du_frame1'60'frame2_178 v0 v3
du_frame1'60'frame2_178 ::
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_frame1'60'frame2_178 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
      (coe du_frame1'60'frame1'43'4_176 (coe v0)) (coe v1)
-- Once.CCC.Target.X86-32.Layout.init-frame-slot-at-base
d_init'45'frame'45'slot'45'at'45'base_184 ::
  (Integer -> Maybe Integer) ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_init'45'frame'45'slot'45'at'45'base_184 = erased

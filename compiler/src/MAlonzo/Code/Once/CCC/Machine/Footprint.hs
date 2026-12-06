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

module MAlonzo.Code.Once.CCC.Machine.Footprint where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Machine.Footprint.HeapOp
d_HeapOp_8 = ()
data T_HeapOp_8 = C_h'45'alloc_10 Integer | C_h'45'free_12 Integer
-- Once.CCC.Machine.Footprint.ctrl-of
d_ctrl'45'of_14 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_2768
d_ctrl'45'of_14 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2852 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2854
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2860 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_2862
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2864 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2866 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2868 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2870 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_2872 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.heap-of
d_heap'45'of_18 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  Maybe T_HeapOp_8
d_heap'45'of_18 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2852 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2854
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2860 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_2862
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2864 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'alloc_10 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2866 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2868 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2870 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_h'45'free_12 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_2872 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.room-of
d_room'45'of_24 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_Room_2808
d_room'45'of_24 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2852 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2854
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2860 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_2862
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2864 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2866 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2868 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2870 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_2872 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.FpView
d_FpView_28 a0 = ()
data T_FpView_28
  = C_fv'45'ctrl_32 | C_fv'45'alloc_36 | C_fv'45'free_40 |
    C_fv'45'room_44 | C_fv'45'other_48
-- Once.CCC.Machine.Footprint.fpView
d_fpView_52 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  T_FpView_28
d_fpView_52 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850 v1 v2
        -> coe C_fv'45'other_48
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2852 v1 v2
        -> coe C_fv'45'other_48
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_2854
        -> coe C_fv'45'other_48
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2860 v1 v2 v3
        -> coe C_fv'45'other_48
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_2862
        -> coe C_fv'45'other_48
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2864 v1
        -> coe C_fv'45'alloc_36
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2866 v1
        -> coe C_fv'45'other_48
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_2868 v1
        -> coe C_fv'45'ctrl_32
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2870 v1
        -> coe C_fv'45'free_40
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_2872 v1
        -> coe C_fv'45'room_44
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.Footprint.just≢nothing
d_just'8802'nothing_66 ::
  () ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_just'8802'nothing_66 = erased
-- Once.CCC.Machine.Footprint.no-alloc-of
d_no'45'alloc'45'of_72 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'alloc'45'of_72 = erased
-- Once.CCC.Machine.Footprint.no-free-of
d_no'45'free'45'of_82 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'free'45'of_82 = erased
-- Once.CCC.Machine.Footprint.HeapOpView
d_HeapOpView_88 a0 = ()
data T_HeapOpView_88
  = C_ho'45'alloc_92 | C_ho'45'free_96 | C_ho'45'none_100
-- Once.CCC.Machine.Footprint.heapOpView
d_heapOpView_104 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  T_HeapOpView_88
d_heapOpView_104 v0 = coe du_go_114 (coe d_fpView_52 (coe v0))
-- Once.CCC.Machine.Footprint._.go
d_go_114 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  T_FpView_28 -> T_HeapOpView_88
d_go_114 ~v0 ~v1 v2 = du_go_114 v2
du_go_114 :: T_FpView_28 -> T_HeapOpView_88
du_go_114 v0
  = case coe v0 of
      C_fv'45'ctrl_32 -> coe C_ho'45'none_100
      C_fv'45'alloc_36 -> coe C_ho'45'alloc_92
      C_fv'45'free_40 -> coe C_ho'45'free_96
      C_fv'45'room_44 -> coe C_ho'45'none_100
      C_fv'45'other_48 -> coe C_ho'45'none_100
      _ -> MAlonzo.RTE.mazUnreachableError

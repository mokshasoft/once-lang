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

module MAlonzo.Code.Once.Memory.RuntimeContract where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.Memory.MemoryLayoutSemantics

-- Once.Memory.RuntimeContract.RuntimeContract
d_RuntimeContract_8 a0 = ()
data T_RuntimeContract_8
  = C_constructor_100 Integer Integer Integer Integer Integer
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
                      MAlonzo.Code.Data.Nat.Base.T__'8804'__22
-- Once.Memory.RuntimeContract.RuntimeContract.stack-upper
d_stack'45'upper_32 :: T_RuntimeContract_8 -> Integer
d_stack'45'upper_32 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.heap-lower
d_heap'45'lower_34 :: T_RuntimeContract_8 -> Integer
d_heap'45'lower_34 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.heap-upper
d_heap'45'upper_36 :: T_RuntimeContract_8 -> Integer
d_heap'45'upper_36 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.code-lower
d_code'45'lower_38 :: T_RuntimeContract_8 -> Integer
d_code'45'lower_38 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.code-upper
d_code'45'upper_40 :: T_RuntimeContract_8 -> Integer
d_code'45'upper_40 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.stack<heap
d_stack'60'heap_42 ::
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_stack'60'heap_42 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.heap-valid
d_heap'45'valid_44 ::
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_heap'45'valid_44 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.heap<code
d_heap'60'code_46 ::
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_heap'60'code_46 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.code-valid
d_code'45'valid_48 ::
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_code'45'valid_48 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.in-space
d_in'45'space_50 ::
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_in'45'space_50 v0
  = case coe v0 of
      C_constructor_100 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.RuntimeContract.stack-in-space
d_stack'45'in'45'space_52 ::
  Integer ->
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_stack'45'in'45'space_52 ~v0 v1 = du_stack'45'in'45'space_52 v1
du_stack'45'in'45'space_52 ::
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_stack'45'in'45'space_52 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''45'trans_3122
      (coe d_heap'45'lower_34 (coe v0)) (coe d_stack'60'heap_42 (coe v0))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45''60''45'trans_3128
         (coe d_heap'45'valid_44 (coe v0))
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_'60''45'trans_3122
            (coe d_code'45'lower_38 (coe v0)) (coe d_heap'60'code_46 (coe v0))
            (coe
               MAlonzo.Code.Data.Nat.Properties.du_'8804''45''60''45'trans_3128
               (coe d_code'45'valid_48 (coe v0))
               (coe d_in'45'space_50 (coe v0)))))
-- Once.Memory.RuntimeContract.RuntimeContract.stack-bounds
d_stack'45'bounds_54 ::
  Integer ->
  T_RuntimeContract_8 ->
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
d_stack'45'bounds_54 ~v0 v1 = du_stack'45'bounds_54 v1
du_stack'45'bounds_54 ::
  T_RuntimeContract_8 ->
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
du_stack'45'bounds_54 v0
  = coe
      MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.C_constructor_22
      (coe (0 :: Integer)) (coe d_stack'45'upper_32 (coe v0))
      (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
-- Once.Memory.RuntimeContract.RuntimeContract.heap-bounds
d_heap'45'bounds_56 ::
  Integer ->
  T_RuntimeContract_8 ->
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
d_heap'45'bounds_56 ~v0 v1 = du_heap'45'bounds_56 v1
du_heap'45'bounds_56 ::
  T_RuntimeContract_8 ->
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
du_heap'45'bounds_56 v0
  = coe
      MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.C_constructor_22
      (coe d_heap'45'lower_34 (coe v0)) (coe d_heap'45'upper_36 (coe v0))
      (coe d_heap'45'valid_44 (coe v0))
-- Once.Memory.RuntimeContract.RuntimeContract.code-bounds
d_code'45'bounds_58 ::
  Integer ->
  T_RuntimeContract_8 ->
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
d_code'45'bounds_58 ~v0 v1 = du_code'45'bounds_58 v1
du_code'45'bounds_58 ::
  T_RuntimeContract_8 ->
  MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.T_RegionBounds_8
du_code'45'bounds_58 v0
  = coe
      MAlonzo.Code.Once.Memory.MemoryLayoutSemantics.C_constructor_22
      (coe d_code'45'lower_38 (coe v0)) (coe d_code'45'upper_40 (coe v0))
      (coe d_code'45'valid_48 (coe v0))
-- Once.Memory.RuntimeContract.RuntimeContract.gap
d_gap_66 ::
  Integer ->
  T_RuntimeContract_8 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_gap_66 = erased
-- Once.Memory.RuntimeContract.RuntimeContract.stack<code
d_stack'60'code_74 ::
  Integer ->
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_stack'60'code_74 ~v0 v1 = du_stack'60'code_74 v1
du_stack'60'code_74 ::
  T_RuntimeContract_8 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_stack'60'code_74 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''45'trans_3122
      (coe d_heap'45'lower_34 (coe v0)) (coe d_stack'60'heap_42 (coe v0))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45''60''45'trans_3128
         (coe d_heap'45'valid_44 (coe v0)) (coe d_heap'60'code_46 (coe v0)))
-- Once.Memory.RuntimeContract.RuntimeContract.intervals-disjoint
d_intervals'45'disjoint_78 ::
  Integer ->
  T_RuntimeContract_8 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_intervals'45'disjoint_78 ~v0 ~v1 ~v2
  = du_intervals'45'disjoint_78
du_intervals'45'disjoint_78 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_intervals'45'disjoint_78
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)
-- Once.Memory.RuntimeContract.Aligned
d_Aligned_102 :: Integer -> Integer -> ()
d_Aligned_102 = erased
-- Once.Memory.RuntimeContract.HostContract
d_HostContract_116 a0 a1 a2 = ()
data T_HostContract_116
  = C_constructor_132 AgdaAny MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
-- Once.Memory.RuntimeContract.HostContract.top-in-stack
d_top'45'in'45'stack_128 :: T_HostContract_116 -> AgdaAny
d_top'45'in'45'stack_128 v0
  = case coe v0 of
      C_constructor_132 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.HostContract.top-aligned
d_top'45'aligned_130 ::
  T_HostContract_116 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_top'45'aligned_130 v0
  = case coe v0 of
      C_constructor_132 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Memory.RuntimeContract.aligned-to
d_aligned'45'to_140 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_aligned'45'to_140 ~v0 ~v1 ~v2 v3 v4 = du_aligned'45'to_140 v3 v4
du_aligned'45'to_140 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_aligned'45'to_140 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe mulInt (coe v4) (coe v2)) erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError

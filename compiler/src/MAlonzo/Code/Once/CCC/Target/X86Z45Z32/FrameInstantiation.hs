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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z32.FrameInstantiation where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Arith.Machine.TwoAddr
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Layout
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.Memory.StackSlots
import qualified MAlonzo.Code.Once.Spec.Float.Dyadic
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg
import qualified MAlonzo.Code.Relation.Binary.Definitions
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.CCC.Target.X86-32.FrameInstantiation.X86-32Frame
d_X86'45'32Frame_10 :: ()
d_X86'45'32Frame_10 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation.frame-sp
d_frame'45'sp_12 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.Memory.StackSlots.T_StackAddr_14
d_frame'45'sp_12 v0
  = coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v0)
-- Once.CCC.Target.X86-32.FrameInstantiation.frame-depth
d_frame'45'depth_14 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_frame'45'depth_14 v0
  = coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)
-- Once.CCC.Target.X86-32.FrameInstantiation._x86-32-≟F_
d__x86'45'32'45''8799'F__16 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__x86'45'32'45''8799'F__16 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> let v6
                        = coe
                            MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                            erased
                            (\ v6 ->
                               coe
                                 MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                 (coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v2)))
                            (coe
                               MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                               (coe
                                  eqInt (coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v2))
                                  (coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v4)))
                               (coe
                                  MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                  (coe
                                     eqInt
                                     (coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v2))
                                     (coe
                                        MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                        (coe v4))))) in
                  coe
                    (case coe v6 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
                         -> if coe v7
                              then let v9
                                         = seq
                                             (coe v8)
                                             (coe
                                                MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                (coe v7)
                                                (coe
                                                   MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                                                   erased)) in
                                   coe
                                     (case coe v9 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
                                          -> if coe v10
                                               then coe
                                                      seq (coe v11)
                                                      (let v12
                                                             = coe
                                                                 MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                                                 erased
                                                                 (\ v12 ->
                                                                    coe
                                                                      MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                                                      (coe v3))
                                                                 (coe
                                                                    MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                                                    (coe
                                                                       eqInt (coe v3) (coe v5))) in
                                                       coe
                                                         (case coe v12 of
                                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v13 v14
                                                              -> if coe v13
                                                                   then coe
                                                                          seq (coe v14)
                                                                          (coe
                                                                             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                                             (coe v13)
                                                                             (coe
                                                                                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                                                                                erased))
                                                                   else coe
                                                                          seq (coe v14)
                                                                          (coe
                                                                             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                                             (coe v13)
                                                                             (coe
                                                                                MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                                                            _ -> MAlonzo.RTE.mazUnreachableError))
                                               else coe
                                                      seq (coe v11)
                                                      (coe
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                         (coe v10)
                                                         (coe
                                                            MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                              else (let v9
                                          = seq
                                              (coe v8)
                                              (coe
                                                 MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                 (coe v7)
                                                 (coe
                                                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)) in
                                    coe
                                      (case coe v9 of
                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
                                           -> if coe v10
                                                then coe
                                                       seq (coe v11)
                                                       (let v12
                                                              = coe
                                                                  MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                                                  erased
                                                                  (\ v12 ->
                                                                     coe
                                                                       MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                                                       (coe v3))
                                                                  (coe
                                                                     MAlonzo.Code.Relation.Nullary.Decidable.Core.d_T'63'_72
                                                                     (coe
                                                                        eqInt (coe v3) (coe v5))) in
                                                        coe
                                                          (case coe v12 of
                                                             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v13 v14
                                                               -> if coe v13
                                                                    then coe
                                                                           seq (coe v14)
                                                                           (coe
                                                                              MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                                              (coe v13)
                                                                              (coe
                                                                                 MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                                                                                 erased))
                                                                    else coe
                                                                           seq (coe v14)
                                                                           (coe
                                                                              MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                                              (coe v13)
                                                                              (coe
                                                                                 MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                                                             _ -> MAlonzo.RTE.mazUnreachableError))
                                                else coe
                                                       seq (coe v11)
                                                       (coe
                                                          MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                          (coe v10)
                                                          (coe
                                                             MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                                         _ -> MAlonzo.RTE.mazUnreachableError))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-frame-base
d_x86'45'32'45'frame'45'base_74 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_x86'45'32'45'frame'45'base_74 v0
  = coe
      MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
      (coe d_frame'45'sp_12 (coe v0))
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-slot-addr
d_x86'45'32'45'slot'45'addr_78 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer -> Integer
d_x86'45'32'45'slot'45'addr_78 v0 v1
  = coe
      addInt (coe d_x86'45'32'45'frame'45'base_74 (coe v0))
      (coe
         mulInt (coe v1)
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_word'45'size_10))
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-slot-addr-eq
d_x86'45'32'45'slot'45'addr'45'eq_88 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_x86'45'32'45'slot'45'addr'45'eq_88 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-slot-zero-at-base
d_x86'45'32'45'slot'45'zero'45'at'45'base_96 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_x86'45'32'45'slot'45'zero'45'at'45'base_96 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-slot-addr-suc
d_x86'45'32'45'slot'45'addr'45'suc_108 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_x86'45'32'45'slot'45'addr'45'suc_108 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-slot-injective
d_x86'45'32'45'slot'45'injective_126 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_x86'45'32'45'slot'45'injective_126 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation._x86-32-≺_
d__x86'45'32'45''8826'__130 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> ()
d__x86'45'32'45''8826'__130 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-≺-trans
d_x86'45'32'45''8826''45'trans_142 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_x86'45'32'45''8826''45'trans_142 ~v0 v1 v2 v3 v4
  = du_x86'45'32'45''8826''45'trans_142 v1 v2 v3 v4
du_x86'45'32'45''8826''45'trans_142 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_x86'45'32'45''8826''45'trans_142 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                    (coe
                       MAlonzo.Code.Data.Nat.Properties.du_'60''45'trans_3122
                       (coe d_frame'45'depth_14 (coe v0)) (coe v5) (coe v4))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
               -> coe seq (coe v5) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> case coe v3 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7 -> coe v3
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
                      -> case coe v7 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                             -> case coe v0 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                                    -> coe
                                         MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                            (coe
                                               MAlonzo.Code.Data.Nat.Properties.du_'60''45'trans_3122
                                               (coe
                                                  d_x86'45'32'45'frame'45'base_74
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                     (coe v10) (coe d_frame'45'depth_14 (coe v1))))
                                               (coe v6) (coe v9)))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-≺-irrefl
d_x86'45'32'45''8826''45'irrefl_158 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_x86'45'32'45''8826''45'irrefl_158 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-≺-compare
d_x86'45'32'45''8826''45'compare_168 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_x86'45'32'45''8826''45'compare_168 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> let v6
                        = coe
                            MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                            erased
                            (\ v6 ->
                               coe
                                 MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                 (coe v5))
                            (coe
                               MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                               (coe eqInt (coe v5) (coe v3))
                               (coe
                                  MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                  (coe eqInt (coe v5) (coe v3)))) in
                  coe
                    (case coe v6 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
                         -> if coe v7
                              then case coe v8 of
                                     MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                                       -> let v10
                                                = MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                    (coe v2) in
                                          coe
                                            (let v11
                                                   = MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                       (coe v4) in
                                             coe
                                               (let v12
                                                      = coe
                                                          MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                                          erased
                                                          (\ v12 ->
                                                             coe
                                                               MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                                               (coe
                                                                  MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                  (coe v2)))
                                                          (coe
                                                             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                             (coe
                                                                eqInt
                                                                (coe
                                                                   MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                   (coe v2))
                                                                (coe
                                                                   MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                   (coe v4)))
                                                             (coe
                                                                MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                (coe
                                                                   eqInt
                                                                   (coe
                                                                      MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                      (coe v2))
                                                                   (coe
                                                                      MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                      (coe v4))))) in
                                                coe
                                                  (case coe v12 of
                                                     MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v13 v14
                                                       -> if coe v13
                                                            then coe
                                                                   seq (coe v14)
                                                                   (coe
                                                                      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                      (coe
                                                                         MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                         erased))
                                                            else (let v15
                                                                        = seq
                                                                            (coe v14)
                                                                            (let v15
                                                                                   = ltInt
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                                          (coe v2))
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                                          (coe
                                                                                             v4)) in
                                                                             coe
                                                                               (if coe v15
                                                                                  then coe
                                                                                         seq
                                                                                         (coe
                                                                                            MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                                            (coe
                                                                                               v15))
                                                                                         (coe
                                                                                            MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                                            (coe
                                                                                               MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
                                                                                               (coe
                                                                                                  v10)))
                                                                                  else coe
                                                                                         seq
                                                                                         (coe
                                                                                            MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                                            (coe
                                                                                               v15))
                                                                                         (coe
                                                                                            MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                                            (coe
                                                                                               MAlonzo.Code.Data.Nat.Properties.du_'8804''8743''8802''8658''60'_3060
                                                                                               (coe
                                                                                                  v10)
                                                                                               (coe
                                                                                                  MAlonzo.Code.Data.Nat.Properties.du_'8814''8658''8805'_3044
                                                                                                  (coe
                                                                                                     v10)
                                                                                                  (coe
                                                                                                     v11)))))) in
                                                                  coe
                                                                    (case coe v15 of
                                                                       MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v16
                                                                         -> coe
                                                                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                              (coe
                                                                                 MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                 (coe
                                                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                    erased
                                                                                    (coe v16)))
                                                                       MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v17
                                                                         -> coe
                                                                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                              (coe
                                                                                 MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                 erased)
                                                                       MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v18
                                                                         -> coe
                                                                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                              (coe
                                                                                 MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                 (coe
                                                                                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                       erased
                                                                                       (coe v18))))
                                                                       _ -> MAlonzo.RTE.mazUnreachableError))
                                                     _ -> MAlonzo.RTE.mazUnreachableError)))
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              else (let v9
                                          = seq
                                              (coe v8)
                                              (let v9 = ltInt (coe v5) (coe v3) in
                                               coe
                                                 (if coe v9
                                                    then coe
                                                           seq
                                                           (coe
                                                              MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                              (coe v9))
                                                           (coe
                                                              MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                              (coe
                                                                 MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
                                                                 (coe v5)))
                                                    else coe
                                                           seq
                                                           (coe
                                                              MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                              (coe v9))
                                                           (coe
                                                              MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                              (coe
                                                                 MAlonzo.Code.Data.Nat.Properties.du_'8804''8743''8802''8658''60'_3060
                                                                 (coe v5)
                                                                 (coe
                                                                    MAlonzo.Code.Data.Nat.Properties.du_'8814''8658''8805'_3044
                                                                    (coe v5) (coe v3)))))) in
                                    coe
                                      (case coe v9 of
                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v10
                                           -> coe
                                                MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                (coe
                                                   MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                   (coe v10))
                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v11
                                           -> let v13
                                                    = MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                        (coe v2) in
                                              coe
                                                (let v14
                                                       = MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                           (coe v4) in
                                                 coe
                                                   (let v15
                                                          = coe
                                                              MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                                                              erased
                                                              (\ v15 ->
                                                                 coe
                                                                   MAlonzo.Code.Data.Nat.Properties.du_'8801''8658''8801''7495'_2786
                                                                   (coe
                                                                      MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                      (coe v2)))
                                                              (coe
                                                                 MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                                 (coe
                                                                    eqInt
                                                                    (coe
                                                                       MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                       (coe v2))
                                                                    (coe
                                                                       MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                       (coe v4)))
                                                                 (coe
                                                                    MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                    (coe
                                                                       eqInt
                                                                       (coe
                                                                          MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                          (coe v2))
                                                                       (coe
                                                                          MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                          (coe v4))))) in
                                                    coe
                                                      (case coe v15 of
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                                           -> if coe v16
                                                                then coe
                                                                       seq (coe v17)
                                                                       (coe
                                                                          MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                          (coe
                                                                             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                             erased))
                                                                else (let v18
                                                                            = seq
                                                                                (coe v17)
                                                                                (let v18
                                                                                       = ltInt
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                                              (coe
                                                                                                 v2))
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.Memory.StackSlots.d_addr_20
                                                                                              (coe
                                                                                                 v4)) in
                                                                                 coe
                                                                                   (if coe v18
                                                                                      then coe
                                                                                             seq
                                                                                             (coe
                                                                                                MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                                                (coe
                                                                                                   v18))
                                                                                             (coe
                                                                                                MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172
                                                                                                (coe
                                                                                                   MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
                                                                                                   (coe
                                                                                                      v13)))
                                                                                      else coe
                                                                                             seq
                                                                                             (coe
                                                                                                MAlonzo.Code.Relation.Nullary.Reflects.d_T'45'reflects_70
                                                                                                (coe
                                                                                                   v18))
                                                                                             (coe
                                                                                                MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188
                                                                                                (coe
                                                                                                   MAlonzo.Code.Data.Nat.Properties.du_'8804''8743''8802''8658''60'_3060
                                                                                                   (coe
                                                                                                      v13)
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Data.Nat.Properties.du_'8814''8658''8805'_3044
                                                                                                      (coe
                                                                                                         v13)
                                                                                                      (coe
                                                                                                         v14)))))) in
                                                                      coe
                                                                        (case coe v18 of
                                                                           MAlonzo.Code.Relation.Binary.Definitions.C_tri'60'_172 v19
                                                                             -> coe
                                                                                  MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                  (coe
                                                                                     MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                     (coe
                                                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                        erased
                                                                                        (coe v19)))
                                                                           MAlonzo.Code.Relation.Binary.Definitions.C_tri'8776'_180 v20
                                                                             -> coe
                                                                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                  (coe
                                                                                     MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                                                     erased)
                                                                           MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v21
                                                                             -> coe
                                                                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                  (coe
                                                                                     MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                     (coe
                                                                                        MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                                        (coe
                                                                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                           erased
                                                                                           (coe
                                                                                              v21))))
                                                                           _ -> MAlonzo.RTE.mazUnreachableError))
                                                         _ -> MAlonzo.RTE.mazUnreachableError)))
                                         MAlonzo.Code.Relation.Binary.Definitions.C_tri'62'_188 v12
                                           -> coe
                                                MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                (coe
                                                   MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                   (coe
                                                      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                      (coe v12)))
                                         _ -> MAlonzo.RTE.mazUnreachableError))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-slot-addr-mono-<
d_x86'45'32'45'slot'45'addr'45'mono'45''60'_252 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_x86'45'32'45'slot'45'addr'45'mono'45''60'_252 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'43''45'mono'691''45''60'_3714
      (coe d_x86'45'32'45'frame'45'base_74 (coe v0))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'42''45'mono'737''45''60'_4240
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_word'45'size_10)
         (coe v1) (coe v2) (coe v3))
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-frame-disjoint-bounded
d_x86'45'32'45'frame'45'disjoint'45'bounded_270 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_x86'45'32'45'frame'45'disjoint'45'bounded_270 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation._.slot₂≥f₂
d_slot'8322''8805'f'8322'_288 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'8322''8805'f'8322'_288 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6
  = du_slot'8322''8805'f'8322'_288 v1
du_slot'8322''8805'f'8322'_288 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'8322''8805'f'8322'_288 v0
  = coe
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Layout.du_slot'45'addr'45''8805''45'base_110
      (coe d_frame'45'sp_12 (coe v0))
-- Once.CCC.Target.X86-32.FrameInstantiation._.slot₁<slot₂
d_slot'8321''60'slot'8322'_290 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'8321''60'slot'8322'_290 ~v0 v1 ~v2 ~v3 ~v4 v5 ~v6
  = du_slot'8321''60'slot'8322'_290 v1 v5
du_slot'8321''60'slot'8322'_290 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'8321''60'slot'8322'_290 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
      (coe v1) (coe du_slot'8322''8805'f'8322'_288 (coe v0))
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-slot-within-capacity-bound
d_x86'45'32'45'slot'45'within'45'capacity'45'bound_300 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_x86'45'32'45'slot'45'within'45'capacity'45'bound_300 v0 ~v1 v2 v3
                                                       v4 v5
  = du_x86'45'32'45'slot'45'within'45'capacity'45'bound_300
      v0 v2 v3 v4 v5
du_x86'45'32'45'slot'45'within'45'capacity'45'bound_300 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_x86'45'32'45'slot'45'within'45'capacity'45'bound_300 v0 v1 v2 v3
                                                        v4
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
      (coe
         du_slot'60'cap'45'addr_318 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe v4)
-- Once.CCC.Target.X86-32.FrameInstantiation._.slot<cap-addr
d_slot'60'cap'45'addr_318 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'60'cap'45'addr_318 v0 ~v1 v2 v3 v4 ~v5
  = du_slot'60'cap'45'addr_318 v0 v2 v3 v4
du_slot'60'cap'45'addr_318 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'60'cap'45'addr_318 v0 v1 v2 v3
  = coe
      d_x86'45'32'45'slot'45'addr'45'mono'45''60'_252 (coe v0) (coe v1)
      (coe v2) (coe v3)
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-frame-disjoint-with-capacity
d_x86'45'32'45'frame'45'disjoint'45'with'45'capacity_330 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_x86'45'32'45'frame'45'disjoint'45'with'45'capacity_330 = erased
-- Once.CCC.Target.X86-32.FrameInstantiation._.slot-bound
d_slot'45'bound_352 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slot'45'bound_352 v0 ~v1 v2 ~v3 v4 ~v5 v6 v7
  = du_slot'45'bound_352 v0 v2 v4 v6 v7
du_slot'45'bound_352 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slot'45'bound_352 v0 v1 v2 v3 v4
  = coe
      du_x86'45'32'45'slot'45'within'45'capacity'45'bound_300 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-shift-frame
d_x86'45'32'45'shift'45'frame_354 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_x86'45'32'45'shift'45'frame_354 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.Memory.StackSlots.C_stack'45'addr_24
                (coe
                   MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                   (MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v2))
                   (mulInt
                      (coe v1)
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_word'45'size_10)))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Layout.d_stack'45'sub'45'preserves''_96
                   (coe MAlonzo.Code.Once.Memory.StackSlots.d_addr_20 (coe v2))
                   (coe
                      mulInt (coe v1)
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_word'45'size_10))
                   (coe
                      MAlonzo.Code.Once.Memory.StackSlots.d_in'45'stack_22 (coe v2))))
             (coe addInt (coe v1) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-shift-≺
d_x86'45'32'45'shift'45''8826'_366 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_x86'45'32'45'shift'45''8826'_366 v0 ~v1 ~v2
  = du_x86'45'32'45'shift'45''8826'_366 v0
du_x86'45'32'45'shift'45''8826'_366 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_x86'45'32'45'shift'45''8826'_366 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe
                MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                (coe
                   MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-shift-below
d_x86'45'32'45'shift'45'below_380 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_x86'45'32'45'shift'45'below_380 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v2 of
             0 -> coe v3
             _ -> case coe v3 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v6
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                           (coe
                              MAlonzo.Code.Data.Nat.Properties.du_'60''45''8804''45'trans_3134
                              (coe v6)
                              (coe
                                 MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636 (coe v5)))
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v6
                      -> coe
                           seq (coe v6)
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe
                                 MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                                 (coe
                                    MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
                                    (coe d_frame'45'depth_14 (coe v1)))))
                    _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.FrameInstantiation.x86-32-frame-semantics
d_x86'45'32'45'frame'45'semantics_396 ::
  MAlonzo.Code.Once.IR.Semantics.Trace.T_Interp_184 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6
d_x86'45'32'45'frame'45'semantics_396 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.FrameSemantics.C_constructor_228
      d__x86'45'32'45''8799'F__16 d_x86'45'32'45'frame'45'base_74
      d_x86'45'32'45'slot'45'addr_78 d_x86'45'32'45'shift'45'frame_354
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.StackGrowth.d_word'45'size_10
      (coe
         MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
         (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26))
      (MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe (4 :: Integer)))
      (coe
         MAlonzo.Code.Once.Target.GpOrder.du_size_92
         (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.d_gp'45'order_36))
      (coe
         MAlonzo.Code.Once.Target.GpOrder.du_sclob_94
         (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.d_gp'45'order_36))
      (\ v2 v3 v4 v5 ->
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
           (coe
              MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_inline'63'_572
              (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop.d_arch_106)
              (coe v4))
           (coe
              MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_inlineL_580
              (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop.d_arch_106)
              (coe v4) (coe v5)))
      (\ v2 v3 v4 v5 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_killsL_590
           (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop.d_arch_106) v4
           v5)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      MAlonzo.Code.Once.Spec.Float.Dyadic.d_binary32_50 v0 v1
      (\ v2 v3 v4 v5 v6 ->
         coe du_x86'45'32'45''8826''45'trans_142 v3 v4 v5 v6)
      d_x86'45'32'45''8826''45'compare_168
      (\ v2 v3 v4 -> coe du_x86'45'32'45'shift'45''8826'_366 v2)
      d_x86'45'32'45'shift'45'below_380

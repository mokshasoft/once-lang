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

module MAlonzo.Code.Once.CCC.Target.Peephole where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base

-- Once.CCC.Target.Peephole.PeepArch
d_PeepArch_8 = ()
data T_PeepArch_8
  = C_constructor_42 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> Maybe AgdaAny) (AgdaAny -> Maybe AgdaAny)
                     (AgdaAny -> Bool) (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny -> Maybe AgdaAny)
-- Once.CCC.Target.Peephole.PeepArch.Reg
d_Reg_26 :: T_PeepArch_8 -> ()
d_Reg_26 = erased
-- Once.CCC.Target.Peephole.PeepArch.Ins
d_Ins_28 :: T_PeepArch_8 -> ()
d_Ins_28 = erased
-- Once.CCC.Target.Peephole.PeepArch.sameR
d_sameR_30 :: T_PeepArch_8 -> AgdaAny -> AgdaAny -> Bool
d_sameR_30 v0
  = case coe v0 of
      C_constructor_42 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.PeepArch.sets
d_sets_32 :: T_PeepArch_8 -> AgdaAny -> Maybe AgdaAny
d_sets_32 v0
  = case coe v0 of
      C_constructor_42 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.PeepArch.tests
d_tests_34 :: T_PeepArch_8 -> AgdaAny -> Maybe AgdaAny
d_tests_34 v0
  = case coe v0 of
      C_constructor_42 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.PeepArch.zOnly
d_zOnly_36 :: T_PeepArch_8 -> AgdaAny -> Bool
d_zOnly_36 v0
  = case coe v0 of
      C_constructor_42 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.PeepArch.keeps
d_keeps_38 :: T_PeepArch_8 -> AgdaAny -> AgdaAny -> Bool
d_keeps_38 v0
  = case coe v0 of
      C_constructor_42 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.PeepArch.fuse
d_fuse_40 :: T_PeepArch_8 -> AgdaAny -> AgdaAny -> Maybe AgdaAny
d_fuse_40 v0
  = case coe v0 of
      C_constructor_42 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.Peep._.Ins
d_Ins_50 :: T_PeepArch_8 -> ()
d_Ins_50 = erased
-- Once.CCC.Target.Peephole.Peep._.Reg
d_Reg_52 :: T_PeepArch_8 -> ()
d_Reg_52 = erased
-- Once.CCC.Target.Peephole.Peep._.fuse
d_fuse_54 :: T_PeepArch_8 -> AgdaAny -> AgdaAny -> Maybe AgdaAny
d_fuse_54 v0 = coe d_fuse_40 (coe v0)
-- Once.CCC.Target.Peephole.Peep._.keeps
d_keeps_56 :: T_PeepArch_8 -> AgdaAny -> AgdaAny -> Bool
d_keeps_56 v0 = coe d_keeps_38 (coe v0)
-- Once.CCC.Target.Peephole.Peep._.sameR
d_sameR_58 :: T_PeepArch_8 -> AgdaAny -> AgdaAny -> Bool
d_sameR_58 v0 = coe d_sameR_30 (coe v0)
-- Once.CCC.Target.Peephole.Peep._.sets
d_sets_60 :: T_PeepArch_8 -> AgdaAny -> Maybe AgdaAny
d_sets_60 v0 = coe d_sets_32 (coe v0)
-- Once.CCC.Target.Peephole.Peep._.tests
d_tests_62 :: T_PeepArch_8 -> AgdaAny -> Maybe AgdaAny
d_tests_62 v0 = coe d_tests_34 (coe v0)
-- Once.CCC.Target.Peephole.Peep._.zOnly
d_zOnly_64 :: T_PeepArch_8 -> AgdaAny -> Bool
d_zOnly_64 v0 = coe d_zOnly_36 (coe v0)
-- Once.CCC.Target.Peephole.Peep.fuseW
d_fuseW_66 :: T_PeepArch_8 -> AgdaAny -> [AgdaAny] -> [AgdaAny]
d_fuseW_66 v0 v1 v2
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v2)
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v5 -> d_fuseW_66 (coe v0) (coe v5) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
                (coe d_fuseW_66 (coe v0) (coe v3) (coe v4)))
             (coe d_fuse_40 v0 v1 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.Peep.nextZ
d_nextZ_78 :: T_PeepArch_8 -> Bool -> [AgdaAny] -> Bool
d_nextZ_78 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v1)
             (coe d_zOnly_36 v0 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.Peep.same
d_same_86 :: T_PeepArch_8 -> Maybe AgdaAny -> Maybe AgdaAny -> Bool
d_same_86 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe d_sameR_30 v0 v3 v4
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.Peep.after
d_after_94 ::
  T_PeepArch_8 ->
  Maybe AgdaAny -> AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_after_94 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4 -> coe v3
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe d_keeps_38 v0 v4 v2) (coe v1) (coe v3)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.Peep.flags
d_flags_108 ::
  T_PeepArch_8 -> Maybe AgdaAny -> [AgdaAny] -> [AgdaAny]
d_flags_108 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                d_nextZ_78 (coe v0)
                (coe d_same_86 (coe v0) (coe v1) (coe d_tests_34 v0 v3)) (coe v4))
             (coe d_flags_108 (coe v0) (coe v1) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe
                   d_flags_108 (coe v0)
                   (coe d_after_94 (coe v0) (coe v1) (coe v3) (coe d_sets_32 v0 v3))
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.Peephole.Peep.peep
d_peep_118 :: T_PeepArch_8 -> [AgdaAny] -> [AgdaAny]
d_peep_118 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             d_flags_108 (coe v0)
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             (coe d_fuseW_66 (coe v0) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
